import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2`

Given a linear hypergraph `L` on `13` points with one 4-block `b₁` and ten triples, every point
on at most `3` blocks of `L_3`, and a balanced proper 7-colouring `c3` of `L_3` (colour `6` holding
only `b₁` and every other colour holding at most `2` triples), we construct a family `N0` of
pairwise-disjoint matchings of 2-blocks (with `N0 6 = ∅` and each `N0 c` disjoint from the blocks
of colour `c`) and a vertex `s` such that every deficient vertex `v` (`d_{L_3}(v) ≤ 2`) has at
most `6` remaining 2-blocks, and at most `5` when `v ∈ b₁` and `v ≠ s`.

We split the six colours `C6 = Fin 7 \ {6}` into `SMALL` (2 triples, 7 free vertices) and `BIG`
(at most 1 triple, 10 or 13 free vertices). First, `exists_small_cover` constructs an optimal
matching family on `SMALL` meeting `need' v = need v - bCount v` for every deficient vertex via
1-swap, recolouring, 2-edge `b1c`-boost, and the `LHS = RHS = 6` equality killer `small_eq6_kill`.
Second, `extend_big_13` (Pattern A: one 0-triple colour) and `extend_two_big_10` (Pattern B: two
1-triple colours, optimized jointly via 1- and 2-colour swaps) extend the family to `C6`.
-/

namespace E19H42BetaPrecover

open Finset
open scoped Classical

abbrev L3 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun b => 3 ≤ b.card

abbrev L2 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2

abbrev d3 (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ((L3 L).filter fun b => v ∈ b).card

abbrev defV (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  3 - d3 L v

abbrev Dset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  univ.filter fun v : Fin 13 => d3 L v ≤ 2

abbrev C6 : Finset (Fin 7) :=
  univ.filter fun c : Fin 7 => c ≠ 6

abbrev triplesOf (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7) (c : Fin 7) :
    Finset ↥(L3 L) :=
  univ.filter fun A => c3 A = c

abbrev Fc (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7) (c : Fin 7) : Finset (Fin 13) :=
  univ.filter fun v : Fin 13 => ∀ A : ↥(L3 L), c3 A = c → v ∉ A.1

abbrev N2 (L : Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 13) :=
  univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ L2 L

abbrev SMALL (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7) : Finset (Fin 7) :=
  C6.filter fun c => (triplesOf L c3 c).card = 2

abbrev BIG (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7) : Finset (Fin 7) :=
  C6.filter fun c => (triplesOf L c3 c).card ≤ 1

abbrev bCount (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7) (v : Fin 13) : ℕ :=
  ((BIG L c3).filter fun c => v ∈ Fc L c3 c).card

abbrev matchedIn (M : Finset (Finset (Fin 13))) (v : Fin 13) : Prop :=
  ∃ e ∈ M, v ∈ e

abbrev degN (N : Fin 7 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (univ.filter fun c : Fin 7 => matchedIn (N c) v).card

structure IsMatch (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7)
    (c : Fin 7) (M : Finset (Finset (Fin 13))) : Prop where
  sub : M ⊆ L2 L
  disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂
  inFc : ∀ e ∈ M, e ⊆ Fc L c3 c

structure ValidOn (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7)
    (S : Finset (Fin 7)) (N : Fin 7 → Finset (Finset (Fin 13))) : Prop where
  matchAt : ∀ c, IsMatch L c3 c (N c)
  pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)
  supp : ∀ c, c ∉ S → N c = ∅

lemma deg_eq_12_n4_one (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * d3 L v + (if v ∈ b₁ then 1 else 0) = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L3 L).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, L3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + (if v ∈ b₁ then 1 else 0) := by
    have hstep : ∑ b ∈ B3, (b.erase v).card = ∑ b ∈ B3, (2 + if b = b₁ then 1 else 0) :=
      sum_congr rfl fun b hb => by
        have hge := (mem_filter.mp (mem_filter.mp hb).1).2
        have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        by_cases hbb : b = b₁
        · rw [if_pos hbb, hbb, hb₁4]
        · rw [if_neg hbb]; have hle := hb3 b hbL hbb; omega
    rw [hstep, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_ite_eq' B3 b₁ (fun _ => 1)]
    have hiff : b₁ ∈ B3 ↔ v ∈ b₁ := by
      simp only [B3, L3, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨⟨hb₁L, by omega⟩, h⟩⟩
    by_cases hvb : v ∈ b₁
    · rw [if_pos (hiff.mpr hvb), if_pos hvb]
    · rw [if_neg (fun h => hvb (hiff.mp h)), if_neg hvb]
  rw [hs2, hs3] at h12
  change B2.card + 2 * B3.card + _ = 12
  omega

lemma mem_N2_ne (L : Finset (Finset (Fin 13))) {v w : Fin 13} (hw : w ∈ N2 L v) : w ≠ v := by
  intro h; subst h
  have h2 := (mem_filter.mp (mem_filter.mp hw).2).2
  simp at h2

lemma mem_N2_symm (L : Finset (Finset (Fin 13))) {v w : Fin 13} (hw : w ∈ N2 L v) :
    v ∈ N2 L w := by
  simp only [N2, mem_filter, mem_univ, true_and] at hw ⊢
  rwa [pair_comm]

lemma mem_N2_iff_no_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v w : Fin 13} :
    w ∈ N2 L v ↔ w ≠ v ∧ ∀ b ∈ L3 L, ¬(v ∈ b ∧ w ∈ b) := by
  constructor
  · intro hw
    have hne := mem_N2_ne L hw
    have he2 := (mem_filter.mp hw).2
    refine ⟨hne, fun b hb ⟨hvb, hwb⟩ => ?_⟩
    have hbL := (mem_filter.mp hb).1
    have hb3 := (mem_filter.mp hb).2
    have heL := (mem_filter.mp he2).1
    have hec := (mem_filter.mp he2).2
    have hne_eb : ({v, w} : Finset (Fin 13)) ≠ b := by
      intro heq; rw [← heq] at hb3; omega
    have hsub : ({v, w} : Finset (Fin 13)) ⊆ ({v, w} : Finset (Fin 13)) ∩ b := by
      intro x hx; rw [mem_inter]; refine ⟨hx, ?_⟩
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := (card_le_card hsub).trans (hlin _ heL b hbL hne_eb)
    rw [card_pair hne.symm] at hle; omega
  · rintro ⟨hne, hno⟩
    obtain ⟨e, heL, hve, hwe⟩ := hcov v w hne.symm
    have he_lt3 : e.card < 3 := by
      by_contra hge
      exact hno e (mem_filter.mpr ⟨heL, by omega⟩) ⟨hve, hwe⟩
    have he2 : e.card = 2 := by have := hsize e heL; omega
    have hsub : ({v, w} : Finset (Fin 13)) ⊆ e :=
      insert_subset hve (singleton_subset_iff.mpr hwe)
    have heq : ({v, w} : Finset (Fin 13)) = e :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hne.symm, he2])
    exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨heq ▸ heL, heq ▸ he2⟩⟩

lemma card_N2_eq (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    (N2 L v).card = (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  refine card_bij (fun w _ => ({v, w} : Finset (Fin 13))) ?_ ?_ ?_
  · intro w hw
    have he := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2, mem_insert_self v {w}⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 := mem_N2_ne L hw₁
    have hmem : w₁ ∈ ({v, w₂} : Finset (Fin 13)) :=
      heq ▸ (mem_insert_of_mem (mem_singleton_self w₁))
    simp only [mem_insert, mem_singleton] at hmem
    exact hmem.resolve_left h1
  · intro e he
    have heL := (mem_filter.mp he).1
    have he2 := (mem_filter.mp he).2.1
    have hve := (mem_filter.mp he).2.2
    have h1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hve, he2]
    obtain ⟨w, hw⟩ := card_eq_one.mp h1
    have hwe : w ∈ e.erase v := hw ▸ mem_singleton_self w
    have heq : ({v, w} : Finset (Fin 13)) = e := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | rfl); exact hve; exact (mem_erase.mp hwe).2
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        · right
          have hx' : x ∈ e.erase v := mem_erase.mpr ⟨hxv, hx⟩
          rw [hw, mem_singleton] at hx'
          exact hx'
    exact ⟨w, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨heq.symm ▸ heL, heq.symm ▸ he2⟩⟩, heq⟩

lemma card_N2_formula (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (v : Fin 13) :
    (N2 L v).card + 2 * d3 L v + (if v ∈ b₁ then 1 else 0) = 12 := by
  rw [card_N2_eq]
  exact deg_eq_12_n4_one L b₁ hsize hlin hcov hb₁L hb₁4 hb3 v

lemma sum_d3_eq (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) :
    ∑ v : Fin 13, d3 L v = 34 := by
  have hswap : ∑ v : Fin 13, d3 L v = ∑ b ∈ L3 L, b.card := by
    simp only [d3, card_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← card_filter]
    congr 1; ext x; simp
  rw [hswap]
  have hb₁L3 : b₁ ∈ L3 L := mem_filter.mpr ⟨hb₁L, by omega⟩
  rw [← add_sum_erase _ _ hb₁L3, hb₁4]
  have hrest : ∑ b ∈ (L3 L).erase b₁, b.card = ∑ _b ∈ (L3 L).erase b₁, 3 := by
    refine sum_congr rfl fun b hb => ?_
    have hne := (mem_erase.mp hb).1
    have hbL3 := (mem_erase.mp hb).2
    have hge := (mem_filter.mp hbL3).2
    have hle := hb3 b (mem_filter.mp hbL3).1 hne
    omega
  rw [hrest, sum_const, card_erase_of_mem hb₁L3, hL3]; norm_num

lemma sum_defV_eq (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3) :
    ∑ v ∈ Dset L, defV L v = 5 := by
  have hall : ∑ v : Fin 13, defV L v = 5 := by
    have hadd : ∑ v : Fin 13, (defV L v + d3 L v) = ∑ _v : Fin 13, 3 :=
      sum_congr rfl fun v _ => by have := hdeg v; dsimp [defV]; omega
    rw [sum_add_distrib, sum_d3_eq L b₁ hL3 hb₁L hb₁4 hb3, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul] at hadd
    omega
  rw [← hall]
  refine sum_subset (subset_univ _) fun v _ hv => ?_
  simp only [Dset, mem_filter, mem_univ, true_and, not_le] at hv
  have := hdeg v; dsimp [defV]; omega

lemma card_Dset_le_five (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3) :
    (Dset L).card ≤ 5 := by
  have h1 : (Dset L).card = ∑ _v ∈ Dset L, 1 := by simp
  have h2 : ∑ _v ∈ Dset L, 1 ≤ ∑ v ∈ Dset L, defV L v :=
    sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; dsimp [defV]; omega
  rw [sum_defV_eq L b₁ hL3 hb₁L hb₁4 hb3 hdeg] at h2
  omega

lemma card_C6 : C6.card = 6 := by decide

lemma block_card_of_c3_ne6 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (A : ↥(L3 L)) (hA : c3 A ≠ 6) : A.1.card = 3 := by
  have hne4 : A.1.card ≠ 4 := fun h => hA ((hc6 A).mpr h)
  have hne_b1 : A.1 ≠ b₁ := fun h => hne4 (h ▸ hb₁4)
  have hge := (mem_filter.mp A.2).2
  have hle := hb3 A.1 (mem_filter.mp A.2).1 hne_b1
  omega

lemma card_Fc_eq (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    {c : Fin 7} (hc : c ∈ C6) :
    (Fc L c3 c).card + 3 * (triplesOf L c3 c).card = 13 := by
  have hcne : c ≠ 6 := (mem_filter.mp hc).2
  let U := (triplesOf L c3 c).biUnion (fun A : ↥(L3 L) => A.1)
  have hpw : (triplesOf L c3 c : Set ↥(L3 L)).PairwiseDisjoint (fun A => A.1) := by
    intro A hA B hB hne
    change Disjoint A.1 B.1
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne'
    exact hc3 A B hne (nonempty_iff_ne_empty.mpr hne')
      ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hU : U.card = 3 * (triplesOf L c3 c).card := by
    rw [card_biUnion hpw]
    calc ∑ A ∈ triplesOf L c3 c, A.1.card
        = ∑ _A ∈ triplesOf L c3 c, 3 := sum_congr rfl fun A hA =>
          block_card_of_c3_ne6 L b₁ c3 hb₁4 hb3 hc6 A ((mem_filter.mp hA).2 ▸ hcne)
      _ = 3 * (triplesOf L c3 c).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcomp : Fc L c3 c = univ \ U := by
    ext v
    simp only [Fc, U, triplesOf, mem_filter, mem_sdiff, mem_univ, true_and, mem_biUnion, not_exists,
      not_and]
  rw [hcomp, card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU]
  have hUle : 3 * (triplesOf L c3 c).card ≤ 13 := by
    rw [← hU]; exact (card_le_univ U).trans (by rw [Fintype.card_fin])
  omega

lemma card_N2_inter_Fc_ge (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7)
    (v : Fin 13) (c : Fin 7) :
    (N2 L v).card + (Fc L c3 c).card ≤ (N2 L v ∩ Fc L c3 c).card + 13 := by
  have hun : (N2 L v ∪ Fc L c3 c).card ≤ 13 :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have h1 := card_union_add_card_inter (N2 L v) (Fc L c3 c)
  omega

lemma card_b1_inter_N2_ge (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    {v : Fin 13} (hv : v ∉ b₁) :
    4 ≤ (b₁ ∩ N2 L v).card + d3 L v := by
  have hpart : (b₁ ∩ N2 L v).card + (b₁ \ N2 L v).card = 4 := by
    have h1 := card_sdiff_add_card_inter b₁ (N2 L v)
    rw [hb₁4] at h1; omega
  have hle : (b₁ \ N2 L v).card ≤ d3 L v := by
    have hex : ∀ w ∈ b₁ \ N2 L v, ∃ b ∈ (L3 L).filter (fun b => v ∈ b), w ∈ b := by
      intro w hw
      have hwb₁ := (mem_sdiff.mp hw).1
      have hwnot := (mem_sdiff.mp hw).2
      have hne : w ≠ v := fun h => hv (h ▸ hwb₁)
      have hnot := mt (mem_N2_iff_no_L3 L hsize hlin hcov).mpr hwnot
      push Not at hnot
      obtain ⟨b, hbL3, hvb, hwb⟩ := hnot hne
      exact ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩, hwb⟩
    choose! f hf using hex
    refine card_le_card_of_injOn f (fun w hw => (hf w hw).1) ?_
    intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    have hfb₁ : f w₁ ≠ b₁ := fun h => hv (h ▸ (mem_filter.mp (hf w₁ hw₁).1).2)
    have hfL : f w₁ ∈ L := (mem_filter.mp (mem_filter.mp (hf w₁ hw₁).1).1).1
    have hsub : ({w₁, w₂} : Finset (Fin 13)) ⊆ f w₁ ∩ b₁ := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_inter.mpr ⟨(hf x hw₁).2, (mem_sdiff.mp hw₁).1⟩
      · exact mem_inter.mpr ⟨heq ▸ (hf x hw₂).2, (mem_sdiff.mp hw₂).1⟩
    have hc := (card_le_card hsub).trans (hlin (f w₁) hfL b₁ hb₁L hfb₁)
    rw [card_pair hne] at hc; omega
  omega

lemma card_free_C6_eq (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (v : Fin 13) :
    (C6.filter fun c => v ∈ Fc L c3 c).card + d3 L v = 6 + (if v ∈ b₁ then 1 else 0) := by
  have hcompl : (C6.filter fun c => v ∈ Fc L c3 c).card +
      (C6.filter fun c => v ∉ Fc L c3 c).card = 6 := by
    rw [card_filter_add_card_filter_not, card_C6]
  have hbij : (((L3 L).filter fun b => v ∈ b).erase b₁).card =
      (C6.filter fun c => v ∉ Fc L c3 c).card := by
    refine card_bij (fun A hA => c3 ⟨A, (mem_filter.mp (mem_erase.mp hA).2).1⟩) ?_ ?_ ?_
    · intro A hA
      have hne := (mem_erase.mp hA).1
      have hAL3 := (mem_filter.mp (mem_erase.mp hA).2).1
      have hvA := (mem_filter.mp (mem_erase.mp hA).2).2
      have hne6 : c3 ⟨A, hAL3⟩ ≠ 6 := by
        intro h6
        have h4 : A.card = 4 := (hc6 ⟨A, hAL3⟩).mp h6
        have h3 := hb3 A (mem_filter.mp hAL3).1 hne
        omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne6⟩, ?_⟩
      simp only [Fc, mem_filter, mem_univ, true_and, not_forall, not_not]
      exact ⟨⟨A, hAL3⟩, rfl, hvA⟩
    · intro A hA B hB heq
      by_contra hne
      have hAL3 := (mem_filter.mp (mem_erase.mp hA).2).1
      have hBL3 := (mem_filter.mp (mem_erase.mp hB).2).1
      have hvA := (mem_filter.mp (mem_erase.mp hA).2).2
      have hvB := (mem_filter.mp (mem_erase.mp hB).2).2
      exact hc3 ⟨A, hAL3⟩ ⟨B, hBL3⟩ (fun h => hne (congrArg Subtype.val h))
        ⟨v, mem_inter.mpr ⟨hvA, hvB⟩⟩ heq
    · intro c hc
      have hc6ne := (mem_filter.mp (mem_filter.mp hc).1).2
      have hnot := (mem_filter.mp hc).2
      simp only [Fc, mem_filter, mem_univ, true_and, not_forall, not_not] at hnot
      obtain ⟨A, hAc, hvA⟩ := hnot
      have hneb1 : A.1 ≠ b₁ := by
        intro h
        have h4 : A.1.card = 4 := h ▸ hb₁4
        exact hc6ne (hAc.symm.trans ((hc6 A).mpr h4))
      exact ⟨A.1, mem_erase.mpr ⟨hneb1, mem_filter.mpr ⟨A.2, hvA⟩⟩, hAc⟩
  have herase : (((L3 L).filter fun b => v ∈ b).erase b₁).card + (if v ∈ b₁ then 1 else 0) =
      d3 L v := by
    dsimp only [d3]
    by_cases hvb : v ∈ b₁
    · have hbmem : b₁ ∈ (L3 L).filter fun b => v ∈ b :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hvb⟩
      rw [if_pos hvb, card_erase_of_mem hbmem]
      have hpos : 0 < ((L3 L).filter fun b => v ∈ b).card := card_pos.mpr ⟨b₁, hbmem⟩
      omega
    · have hnot : b₁ ∉ (L3 L).filter fun b => v ∈ b := fun h => hvb (mem_filter.mp h).2
      rw [if_neg hvb, erase_eq_of_notMem hnot]; omega
  omega

lemma sum_triples_C6 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4) :
    ∑ c ∈ C6, (triplesOf L c3 c).card = 10 := by
  have htot : ∑ c : Fin 7, (triplesOf L c3 c).card = 11 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := c3) (s := (univ : Finset ↥(L3 L)))
      (t := (univ : Finset (Fin 7))) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_coe, hL3] at h1
    exact h1.symm
  have h6 : (triplesOf L c3 6).card = 1 := by
    have hb₁L3 : b₁ ∈ L3 L := mem_filter.mpr ⟨hb₁L, by omega⟩
    refine card_eq_one.mpr ⟨⟨b₁, hb₁L3⟩, ?_⟩
    ext A
    simp only [triplesOf, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hA
      have h4 := (hc6 A).mp hA
      apply Subtype.ext
      by_contra hne
      have h3 := hb3 A.1 (mem_filter.mp A.2).1 hne
      omega
    · intro hA; rw [hA]; exact (hc6 ⟨b₁, hb₁L3⟩).mpr hb₁4
  have hC6 : C6 = univ.erase (6 : Fin 7) := by
    ext c; simp [C6]
  rw [← add_sum_erase _ _ (mem_univ (6 : Fin 7)), h6] at htot
  rw [hC6]
  omega

lemma big_small_dichotomy (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2) :
    ((BIG L c3).card = 1 ∧ (SMALL L c3).card = 5 ∧
      ∀ c ∈ BIG L c3, (triplesOf L c3 c).card = 0) ∨
    ((BIG L c3).card = 2 ∧ (SMALL L c3).card = 4 ∧
      ∀ c ∈ BIG L c3, (triplesOf L c3 c).card = 1) := by
  have hdisj : Disjoint (SMALL L c3) (BIG L c3) :=
    disjoint_left.mpr fun c hs hb => by
      have := (mem_filter.mp hs).2; have := (mem_filter.mp hb).2; omega
  have hun : SMALL L c3 ∪ BIG L c3 = C6 := by
    ext c; simp only [SMALL, BIG, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hle := hbal c
      by_cases h2 : (triplesOf L c3 c).card = 2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, by omega⟩
  have hcard : (SMALL L c3).card + (BIG L c3).card = 6 := by
    rw [← card_union_of_disjoint hdisj, hun, card_C6]
  have hsum := sum_triples_C6 L b₁ c3 hL3 hb₁L hb₁4 hb3 hc6
  rw [← hun, sum_union hdisj] at hsum
  have hS : ∑ c ∈ SMALL L c3, (triplesOf L c3 c).card = 2 * (SMALL L c3).card := by
    calc ∑ c ∈ SMALL L c3, (triplesOf L c3 c).card
        = ∑ _c ∈ SMALL L c3, 2 := sum_congr rfl fun c hc => (mem_filter.mp hc).2
      _ = 2 * (SMALL L c3).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hBle : ∑ c ∈ BIG L c3, (triplesOf L c3 c).card ≤ (BIG L c3).card :=
    (sum_le_sum fun c hc => (mem_filter.mp hc).2).trans (by simp)
  rw [hS] at hsum
  have hBge : 1 ≤ (BIG L c3).card := by omega
  have hBle2 : (BIG L c3).card ≤ 2 := by omega
  by_cases hB1 : (BIG L c3).card = 1
  · left
    refine ⟨hB1, by omega, fun c hc => ?_⟩
    have h0 : ∑ x ∈ BIG L c3, (triplesOf L c3 x).card = 0 := by omega
    exact (sum_eq_zero_iff.mp h0) c hc
  · right
    have hB2 : (BIG L c3).card = 2 := by omega
    refine ⟨hB2, by omega, fun c hc => ?_⟩
    have h2 : ∑ x ∈ BIG L c3, (triplesOf L c3 x).card = 2 := by omega
    by_contra hne
    have hle1 := (mem_filter.mp hc).2
    have h0 : (triplesOf L c3 c).card = 0 := by omega
    rw [← add_sum_erase _ _ hc, h0, zero_add] at h2
    have hrest : ∑ x ∈ (BIG L c3).erase c, (triplesOf L c3 x).card ≤ ((BIG L c3).erase c).card :=
      (sum_le_sum fun x hx => (mem_filter.mp (mem_erase.mp hx).2).2).trans (by simp)
    rw [card_erase_of_mem hc, hB2] at hrest
    omega

lemma card_bCount_zero_le_one (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2) :
    (univ.filter fun v : Fin 13 => bCount L c3 v = 0).card ≤ 1 := by
  rcases big_small_dichotomy L b₁ c3 hL3 hb₁L hb₁4 hb3 hc6 hbal with
    ⟨hB1, _, hB0⟩ | ⟨hB2, _, hB1t⟩
  · have hemp : (univ.filter fun v : Fin 13 => bCount L c3 v = 0) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      have h0 := (mem_filter.mp hv).2
      obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (BIG L c3).card)
      have hvFc : v ∈ Fc L c3 c := by
        simp only [Fc, mem_filter, mem_univ, true_and]
        intro A hA
        have hpos : 0 < (triplesOf L c3 c).card :=
          card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
        have := hB0 c hc; omega
      have hpos : 0 < bCount L c3 v :=
        card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, hvFc⟩⟩
      omega
    rw [hemp]; simp
  · obtain ⟨c₁, c₂, hne, hpair⟩ := card_eq_two.mp hB2
    have hc₁B : c₁ ∈ BIG L c3 := hpair ▸ mem_insert_self c₁ {c₂}
    have hc₂B : c₂ ∈ BIG L c3 := hpair ▸ mem_insert_of_mem (mem_singleton_self c₂)
    obtain ⟨A₁, hA₁⟩ := card_eq_one.mp (hB1t c₁ hc₁B)
    obtain ⟨A₂, hA₂⟩ := card_eq_one.mp (hB1t c₂ hc₂B)
    have hA₁mem : A₁ ∈ triplesOf L c3 c₁ := by rw [hA₁]; exact mem_singleton_self A₁
    have hA₂mem : A₂ ∈ triplesOf L c3 c₂ := by rw [hA₂]; exact mem_singleton_self A₂
    have hA₁c : c3 A₁ = c₁ := (mem_filter.mp hA₁mem).2
    have hA₂c : c3 A₂ = c₂ := (mem_filter.mp hA₂mem).2
    have hA12ne : A₁.1 ≠ A₂.1 := fun h => hne (hA₁c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hA₂c))
    have hsub : (univ.filter fun v : Fin 13 => bCount L c3 v = 0) ⊆ A₁.1 ∩ A₂.1 := by
      intro v hv
      have h0 := (mem_filter.mp hv).2
      have hnot : ∀ c ∈ BIG L c3, v ∉ Fc L c3 c := by
        intro c hc hvc
        have hpos : 0 < bCount L c3 v := card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, hvc⟩⟩
        omega
      have h1 := hnot c₁ hc₁B
      have h2 := hnot c₂ hc₂B
      simp only [Fc, mem_filter, mem_univ, true_and, not_forall, not_not] at h1 h2
      obtain ⟨B₁, hB₁c, hvB₁⟩ := h1
      obtain ⟨B₂, hB₂c, hvB₂⟩ := h2
      have hB₁eq : B₁ = A₁ := by
        have hm : B₁ ∈ triplesOf L c3 c₁ := mem_filter.mpr ⟨mem_univ _, hB₁c⟩
        rw [hA₁, mem_singleton] at hm; exact hm
      have hB₂eq : B₂ = A₂ := by
        have hm : B₂ ∈ triplesOf L c3 c₂ := mem_filter.mpr ⟨mem_univ _, hB₂c⟩
        rw [hA₂, mem_singleton] at hm; exact hm
      exact mem_inter.mpr ⟨hB₁eq ▸ hvB₁, hB₂eq ▸ hvB₂⟩
    exact (card_le_card hsub).trans
      (hlin A₁.1 (mem_filter.mp A₁.2).1 A₂.1 (mem_filter.mp A₂.2).1 hA12ne)

/- ### Matching helpers -/

lemma edge_eq_pair_of_mem {L : Finset (Finset (Fin 13))} {e : Finset (Fin 13)} {v : Fin 13}
    (he : e ∈ L2 L) (hv : v ∈ e) :
    ∃ w, w ≠ v ∧ e = {v, w} := by
  have he2 := (mem_filter.mp he).2
  have h1 : (e.erase v).card = 1 := by rw [card_erase_of_mem hv, he2]
  obtain ⟨w, hw⟩ := card_eq_one.mp h1
  have hwe : w ∈ e.erase v := hw ▸ mem_singleton_self w
  refine ⟨w, (mem_erase.mp hwe).1, ?_⟩
  ext x; simp only [mem_insert, mem_singleton]
  constructor
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · right
      have hx' : x ∈ e.erase v := mem_erase.mpr ⟨hxv, hx⟩
      rw [hw, mem_singleton] at hx'; exact hx'
  · rintro (rfl | rfl); exact hv; exact (mem_erase.mp hwe).2

lemma partner_of_matched {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {c : Fin 7} {M : Finset (Finset (Fin 13))} (hM : IsMatch L c3 c M)
    {v : Fin 13} (hv : matchedIn M v) :
    ∃ w, w ≠ v ∧ ({v, w} : Finset (Fin 13)) ∈ M := by
  obtain ⟨e, heM, hve⟩ := hv
  obtain ⟨w, hne, rfl⟩ := edge_eq_pair_of_mem (hM.sub heM) hve
  exact ⟨w, hne, heM⟩

lemma partner_unique {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {c : Fin 7} {M : Finset (Finset (Fin 13))} (hM : IsMatch L c3 c M)
    {v w₁ w₂ : Fin 13}
    (h1 : ({v, w₁} : Finset (Fin 13)) ∈ M) (h2 : ({v, w₂} : Finset (Fin 13)) ∈ M) :
    w₁ = w₂ := by
  have heq : ({v, w₁} : Finset (Fin 13)) = {v, w₂} := by
    by_contra hne
    exact disjoint_left.mp (hM.disj _ h1 _ h2 hne) (mem_insert_self v _) (mem_insert_self v _)
  have hne1 : w₁ ≠ v := by
    intro h; subst h
    have hc := (mem_filter.mp (hM.sub h1)).2; simp at hc
  have hm : w₁ ∈ ({v, w₂} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
  simp only [mem_insert, mem_singleton] at hm
  exact hm.resolve_left hne1

lemma matchedIn_erase_pair {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {c : Fin 7} {M : Finset (Finset (Fin 13))} (hM : IsMatch L c3 c M)
    {x y : Fin 13} (hxy : ({x, y} : Finset (Fin 13)) ∈ M) (v : Fin 13) :
    matchedIn (M.erase {x, y}) v ↔ matchedIn M v ∧ v ≠ x ∧ v ≠ y := by
  constructor
  · rintro ⟨e, he, hve⟩
    have hne := (mem_erase.mp he).1
    have heM := (mem_erase.mp he).2
    refine ⟨⟨e, heM, hve⟩, ?_, ?_⟩
    · intro h; subst h
      exact disjoint_left.mp (hM.disj e heM {v, y} hxy hne) hve (mem_insert_self v _)
    · intro h; subst h
      exact disjoint_left.mp (hM.disj e heM {x, v} hxy hne) hve
        (mem_insert_of_mem (mem_singleton_self v))
  · rintro ⟨⟨e, heM, hve⟩, hnx, hny⟩
    refine ⟨e, mem_erase.mpr ⟨?_, heM⟩, hve⟩
    intro heq; rw [heq] at hve
    simp only [mem_insert, mem_singleton] at hve
    exact hve.elim hnx hny

lemma matchedIn_insert_pair (M : Finset (Finset (Fin 13))) (x y v : Fin 13) :
    matchedIn (insert ({x, y} : Finset (Fin 13)) M) v ↔ matchedIn M v ∨ v = x ∨ v = y := by
  constructor
  · rintro ⟨e, he, hve⟩
    rcases mem_insert.mp he with rfl | heM
    · simp only [mem_insert, mem_singleton] at hve; exact Or.inr hve
    · exact Or.inl ⟨e, heM, hve⟩
  · rintro (⟨e, heM, hve⟩ | rfl | rfl)
    · exact ⟨e, mem_insert_of_mem heM, hve⟩
    · exact ⟨{v, y}, mem_insert_self _ _, mem_insert_self _ _⟩
    · exact ⟨{x, v}, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩

lemma isMatch_erase {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {c : Fin 7} {M : Finset (Finset (Fin 13))} (hM : IsMatch L c3 c M) (e : Finset (Fin 13)) :
    IsMatch L c3 c (M.erase e) where
  sub := (erase_subset _ _).trans hM.sub
  disj := fun e₁ h1 e₂ h2 => hM.disj e₁ (mem_erase.mp h1).2 e₂ (mem_erase.mp h2).2
  inFc := fun e' h' => hM.inFc e' (mem_erase.mp h').2

lemma isMatch_insert {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {c : Fin 7} {M : Finset (Finset (Fin 13))} (hM : IsMatch L c3 c M)
    {x y : Fin 13} (hxy : ({x, y} : Finset (Fin 13)) ∈ L2 L)
    (hxFc : x ∈ Fc L c3 c) (hyFc : y ∈ Fc L c3 c)
    (hx : ¬ matchedIn M x) (hy : ¬ matchedIn M y) :
    IsMatch L c3 c (insert {x, y} M) where
  sub := insert_subset hxy hM.sub
  disj := by
    intro e₁ h1 e₂ h2 hne
    rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
    · exact (hne rfl).elim
    · refine disjoint_left.mpr fun z hz1 hz2 => ?_
      simp only [mem_insert, mem_singleton] at hz1
      rcases hz1 with rfl | rfl
      · exact hx ⟨e₂, h2M, hz2⟩
      · exact hy ⟨e₂, h2M, hz2⟩
    · refine disjoint_left.mpr fun z hz1 hz2 => ?_
      simp only [mem_insert, mem_singleton] at hz2
      rcases hz2 with rfl | rfl
      · exact hx ⟨e₁, h1M, hz1⟩
      · exact hy ⟨e₁, h1M, hz1⟩
    · exact hM.disj e₁ h1M e₂ h2M hne
  inFc := by
    intro e he
    rcases mem_insert.mp he with rfl | heM
    · exact insert_subset hxFc (singleton_subset_iff.mpr hyFc)
    · exact hM.inFc e heM

lemma degN_update (N : Fin 7 → Finset (Finset (Fin 13))) (c : Fin 7)
    (M' : Finset (Finset (Fin 13))) (v : Fin 13) :
    degN (Function.update N c M') v + (if matchedIn (N c) v then 1 else 0) =
      degN N v + (if matchedIn M' v then 1 else 0) := by
  let A := univ.filter fun x : Fin 7 => matchedIn (N x) v
  let B := univ.filter fun x : Fin 7 => matchedIn (Function.update N c M' x) v
  have hAe : A.erase c = B.erase c := by
    ext x
    simp only [A, B, mem_erase, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hne, h⟩; exact ⟨hne, by rwa [Function.update_of_ne hne]⟩
    · rintro ⟨hne, h⟩; rw [Function.update_of_ne hne] at h; exact ⟨hne, h⟩
  have hA : (A.erase c).card + (if matchedIn (N c) v then 1 else 0) = A.card := by
    by_cases h : matchedIn (N c) v
    · have hcA : c ∈ A := mem_filter.mpr ⟨mem_univ _, h⟩
      rw [if_pos h, card_erase_of_mem hcA]
      have := card_pos.mpr ⟨c, hcA⟩; omega
    · have hnot : c ∉ A := fun hcA => h (mem_filter.mp hcA).2
      rw [if_neg h, erase_eq_of_notMem hnot]; omega
  have hB : (B.erase c).card + (if matchedIn M' v then 1 else 0) = B.card := by
    by_cases h : matchedIn M' v
    · have hcB : c ∈ B := mem_filter.mpr ⟨mem_univ _, by simpa using h⟩
      rw [if_pos h, card_erase_of_mem hcB]
      have := card_pos.mpr ⟨c, hcB⟩; omega
    · have hnot : c ∉ B := fun hcB => h (by simpa using (mem_filter.mp hcB).2)
      rw [if_neg h, erase_eq_of_notMem hnot]; omega
  change B.card + _ = A.card + _
  rw [← hAe] at hB
  omega

lemma degN_eq_card_biUnion {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {N : Fin 7 → Finset (Finset (Fin 13))}
    (hV : ValidOn L c3 S N) (v : Fin 13) :
    ((univ.biUnion N).filter fun e => v ∈ e).card = degN N v := by
  refine (card_bij (fun c hc => (Classical.choose (mem_filter.mp hc).2)) ?_ ?_ ?_).symm
  · intro c hc
    have hspec := Classical.choose_spec (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨c, mem_univ _, hspec.1⟩, hspec.2⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    have h1 := Classical.choose_spec (mem_filter.mp hc₁).2
    have h2 := Classical.choose_spec (mem_filter.mp hc₂).2
    exact disjoint_left.mp (hV.pdisj c₁ c₂ hne) h1.1 (heq ▸ h2.1)
  · intro e he
    obtain ⟨c, _, hec⟩ := mem_biUnion.mp (mem_filter.mp he).1
    have hve := (mem_filter.mp he).2
    have hc : c ∈ univ.filter fun c : Fin 7 => matchedIn (N c) v :=
      mem_filter.mpr ⟨mem_univ _, ⟨e, hec, hve⟩⟩
    refine ⟨c, hc, ?_⟩
    have hspec := Classical.choose_spec (mem_filter.mp hc).2
    by_contra hne
    exact disjoint_left.mp ((hV.matchAt c).disj _ hspec.1 e hec hne) hspec.2 hve

lemma validOn_update {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {N : Fin 7 → Finset (Finset (Fin 13))}
    (hV : ValidOn L c3 S N) {c : Fin 7} (hcS : c ∈ S) {M' : Finset (Finset (Fin 13))}
    (hM' : IsMatch L c3 c M')
    (hdisj : ∀ c' ≠ c, Disjoint M' (N c')) :
    ValidOn L c3 S (Function.update N c M') where
  matchAt := fun x => by
    by_cases hx : x = c
    · subst hx; simpa using hM'
    · simpa [Function.update_of_ne hx] using hV.matchAt x
  pdisj := fun c₁ c₂ hne => by
    by_cases h1 : c₁ = c
    · subst h1; rw [Function.update_self, Function.update_of_ne hne.symm]
      exact hdisj c₂ hne.symm
    · by_cases h2 : c₂ = c
      · subst h2; rw [Function.update_self, Function.update_of_ne hne]
        exact (hdisj c₁ hne).symm
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hV.pdisj c₁ c₂ hne
  supp := fun x hx => by
    have hne : x ≠ c := fun h => hx (h ▸ hcS)
    rw [Function.update_of_ne hne]
    exact hV.supp x hx

/- ### Score maximization and universal local swap lemmas -/

abbrev scoreOn (D : Finset (Fin 13)) (need : Fin 13 → ℕ)
    (N : Fin 7 → Finset (Finset (Fin 13))) : ℕ :=
  ∑ v ∈ D, min (need v) (degN N v)

abbrev totalEdges (N : Fin 7 → Finset (Finset (Fin 13))) : ℕ :=
  ∑ c : Fin 7, (N c).card

abbrev isCrit (D : Finset (Fin 13)) (need : Fin 13 → ℕ)
    (N : Fin 7 → Finset (Finset (Fin 13))) (v : Fin 13) : Prop :=
  v ∈ D ∧ degN N v ≤ need v

lemma scoreOn_le_sum_need (D : Finset (Fin 13)) (need : Fin 13 → ℕ)
    (N : Fin 7 → Finset (Finset (Fin 13))) :
    scoreOn D need N ≤ ∑ v ∈ D, need v :=
  sum_le_sum fun _ _ => min_le_left _ _

lemma totalEdges_le_bound {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N) :
    totalEdges N ≤ 7 * (L2 L).card := by
  calc ∑ c : Fin 7, (N c).card
      ≤ ∑ _c : Fin 7, (L2 L).card := sum_le_sum fun c _ => card_le_card (hV.matchAt c).sub
    _ = 7 * (L2 L).card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- Among all `N` satisfying predicate `P` (with bounded `scoreOn` and `totalEdges`),
there exists one maximizing `scoreOn` and among maximizers minimizing `totalEdges`. -/
lemma exists_opt_family (D : Finset (Fin 13)) (need : Fin 13 → ℕ)
    (P : (Fin 7 → Finset (Finset (Fin 13))) → Prop)
    (hB : ∀ N, P N → totalEdges N ≤ 1000)
    (hnonempty : ∃ N, P N) :
    ∃ N, P N ∧
      (∀ N', P N' → scoreOn D need N' ≤ scoreOn D need N) ∧
      (∀ N', P N' → scoreOn D need N' = scoreOn D need N → totalEdges N ≤ totalEdges N') := by
  let Mscore := ∑ v ∈ D, need v
  let scores := (Finset.range (Mscore + 1)).filter fun k => ∃ N, P N ∧ scoreOn D need N = k
  obtain ⟨N₀, hN₀⟩ := hnonempty
  have hsne : scores.Nonempty := ⟨scoreOn D need N₀, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (scoreOn_le_sum_need D need N₀)), ⟨N₀, hN₀, rfl⟩⟩⟩
  let kmax := scores.max' hsne
  have hkmax_mem : kmax ∈ scores := max'_mem scores hsne
  have hkmax_ge : ∀ N', P N' → scoreOn D need N' ≤ kmax := fun N' hN' =>
    le_max' scores _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (scoreOn_le_sum_need D need N')), ⟨N', hN', rfl⟩⟩)
  obtain ⟨N₁, hN₁P, hN₁s⟩ := (mem_filter.mp hkmax_mem).2
  let sizes := (Finset.range 1001).filter fun m =>
    ∃ N, P N ∧ scoreOn D need N = kmax ∧ totalEdges N = m
  have hmne : sizes.Nonempty := ⟨totalEdges N₁, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hB N₁ hN₁P)), ⟨N₁, hN₁P, hN₁s, rfl⟩⟩⟩
  let mmin := sizes.min' hmne
  have hmmin_mem : mmin ∈ sizes := min'_mem sizes hmne
  obtain ⟨N, hNP, hNs, hNm⟩ := (mem_filter.mp hmmin_mem).2
  refine ⟨N, hNP, fun N' hN' => hNs.symm ▸ hkmax_ge N' hN', fun N' hN' hEq => ?_⟩
  rw [hNm]
  exact min'_le sizes _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hB N' hN')), ⟨N', hN', hEq.trans hNs, rfl⟩⟩)

lemma scoreOn_strict_of_pointwise (D : Finset (Fin 13)) (need : Fin 13 → ℕ)
    (N N' : Fin 7 → Finset (Finset (Fin 13)))
    (u : Fin 13) (huD : u ∈ D) (hu_lt : degN N u < need u)
    (hu_inc : degN N u < degN N' u)
    (hother : ∀ v ∈ D, v ≠ u → min (need v) (degN N v) ≤ min (need v) (degN N' v)) :
    scoreOn D need N < scoreOn D need N' := by
  refine sum_lt_sum (fun v hv => ?_) ⟨u, huD, ?_⟩
  · by_cases hvu : v = u
    · subst hvu; omega
    · exact hother v hv hvu
  · omega

lemma totalEdges_update (N : Fin 7 → Finset (Finset (Fin 13))) (c : Fin 7)
    (M' : Finset (Finset (Fin 13))) :
    totalEdges (Function.update N c M') + (N c).card = totalEdges N + M'.card := by
  have h1 : (Function.update N c M' c).card + ∑ x ∈ univ.erase c, (Function.update N c M' x).card =
      ∑ x : Fin 7, (Function.update N c M' x).card :=
    add_sum_erase univ (fun x => (Function.update N c M' x).card) (mem_univ c)
  have h2 : (N c).card + ∑ x ∈ univ.erase c, (N x).card = ∑ x : Fin 7, (N x).card :=
    add_sum_erase univ (fun x => (N x).card) (mem_univ c)
  have heq : ∑ x ∈ univ.erase c, (Function.update N c M' x).card =
      ∑ x ∈ univ.erase c, (N x).card :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (mem_erase.mp hx).1]
  rw [Function.update_self, heq] at h1
  change (∑ x : Fin 7, (Function.update N c M' x).card) + (N c).card =
    (∑ x : Fin 7, (N x).card) + M'.card
  omega

/-- Universal Op 0 (Minimality): no edge `{x, y} ∈ N c` can have both endpoints non-critical. -/
lemma no_noncrit_edge {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {D : Finset (Fin 13)} {need : Fin 13 → ℕ}
    {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N)
    {c : Fin 7} (hcS : c ∈ S)
    (hopt_s : ∀ N', ValidOn L c3 S N' → (∀ c' ∈ S, c' ≠ c → N' c' = N c') →
      scoreOn D need N' ≤ scoreOn D need N)
    (hopt_m : ∀ N', ValidOn L c3 S N' → (∀ c' ∈ S, c' ≠ c → N' c' = N c') →
      scoreOn D need N' = scoreOn D need N → totalEdges N ≤ totalEdges N')
    {x y : Fin 13} (hxy : ({x, y} : Finset (Fin 13)) ∈ N c) :
    isCrit D need N x ∨ isCrit D need N y := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hnx, hny⟩ := hboth
  let M' := (N c).erase {x, y}
  let N' := Function.update N c M'
  have hV' : ValidOn L c3 S N' := validOn_update hV hcS (isMatch_erase (hV.matchAt c) _)
    (fun c' hc' => disjoint_of_subset_left (erase_subset _ _) (hV.pdisj c c' hc'.symm))
  have hsame : ∀ c' ∈ S, c' ≠ c → N' c' = N c' := fun c' _ hne => Function.update_of_ne hne M' N
  have hge : scoreOn D need N ≤ scoreOn D need N' := by
    refine sum_le_sum fun v hv => ?_
    have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) =
        degN N v + (if matchedIn M' v then 1 else 0) := degN_update N c M' v
    have hm := matchedIn_erase_pair (hV.matchAt c) hxy v
    by_cases hvx : v = x
    · subst hvx
      have hgt : need v < degN N v := by
        by_contra hle; exact hnx ⟨hv, by omega⟩
      have : degN N' v + 1 = degN N v := by
        have h1 : matchedIn (N c) v := ⟨{v, y}, hxy, mem_insert_self _ _⟩
        have h2 : ¬ matchedIn M' v := by rw [hm]; intro h; exact h.2.1 rfl
        rw [if_pos h1, if_neg h2] at hd; omega
      omega
    · by_cases hvy : v = y
      · subst hvy
        have hgt : need v < degN N v := by
          by_contra hle; exact hny ⟨hv, by omega⟩
        have : degN N' v + 1 = degN N v := by
          have h1 : matchedIn (N c) v := ⟨{x, v}, hxy, mem_insert_of_mem (mem_singleton_self _)⟩
          have h2 : ¬ matchedIn M' v := by rw [hm]; intro h; exact h.2.2 rfl
          rw [if_pos h1, if_neg h2] at hd; omega
        omega
      · have heq_m : matchedIn M' v ↔ matchedIn (N c) v := by
          rw [hm]; exact ⟨fun h => h.1, fun h => ⟨h, hvx, hvy⟩⟩
        have : degN N' v = degN N v := by
          by_cases h1 : matchedIn (N c) v
          · rw [if_pos h1, if_pos (heq_m.mpr h1)] at hd; omega
          · rw [if_neg h1, if_neg (mt heq_m.mp h1)] at hd; omega
        rw [this]
  have hscore_eq : scoreOn D need N' = scoreOn D need N :=
    le_antisymm (hopt_s N' hV' hsame) hge
  have hte : totalEdges N' + (N c).card = totalEdges N + M'.card := totalEdges_update N c M'
  have hcard : M'.card + 1 = (N c).card := by
    rw [card_erase_of_mem hxy]
    have := card_pos.mpr ⟨_, hxy⟩; omega
  have hmle := hopt_m N' hV' hsame hscore_eq
  omega

/-- Universal Op 1 + Op 2: if `u ∈ D` has `degN N u < need u`, `u ∈ Fc c` is unmatched in `N c`,
and `w ∈ N2 u ∩ Fc c` with `{u, w} ∉ ⋃ N`, then `w` is matched in `N c` to some `z ∈ Crit \ {u}`. -/
lemma op12_matched_crit {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {D : Finset (Fin 13)} {need : Fin 13 → ℕ}
    {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N)
    {c : Fin 7} (hcS : c ∈ S)
    (hopt_s : ∀ N', ValidOn L c3 S N' → (∀ c' ∈ S, c' ≠ c → N' c' = N c') →
      scoreOn D need N' ≤ scoreOn D need N)
    {u w : Fin 13} (huD : u ∈ D) (hu_lt : degN N u < need u)
    (huFc : u ∈ Fc L c3 c) (hu_unm : ¬ matchedIn (N c) u)
    (hwN2 : w ∈ N2 L u) (hwFc : w ∈ Fc L c3 c)
    (huw_free : ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c') :
    ∃ z, z ≠ u ∧ z ≠ w ∧ ({w, z} : Finset (Fin 13)) ∈ N c ∧ isCrit D need N z := by
  have huwL2 : ({u, w} : Finset (Fin 13)) ∈ L2 L := (mem_filter.mp hwN2).2
  have hwu : w ≠ u := mem_N2_ne L hwN2
  by_cases hwm : matchedIn (N c) w
  · obtain ⟨z, hzw, hwz⟩ := partner_of_matched (hV.matchAt c) hwm
    have hzu : z ≠ u := fun h => hu_unm ⟨{w, z}, hwz, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    refine ⟨z, hzu, hzw, hwz, ?_⟩
    by_contra hncrit
    let M₁ := (N c).erase {w, z}
    let M' := insert ({u, w} : Finset (Fin 13)) M₁
    let N' := Function.update N c M'
    have hM₁ : IsMatch L c3 c M₁ := isMatch_erase (hV.matchAt c) _
    have hu_unm₁ : ¬ matchedIn M₁ u := fun h => hu_unm ((matchedIn_erase_pair (hV.matchAt c) hwz u).mp h).1
    have hw_unm₁ : ¬ matchedIn M₁ w := fun h => ((matchedIn_erase_pair (hV.matchAt c) hwz w).mp h).2.1 rfl
    have hM' : IsMatch L c3 c M' := isMatch_insert hM₁ huwL2 huFc hwFc hu_unm₁ hw_unm₁
    have hV' : ValidOn L c3 S N' := validOn_update hV hcS hM' fun c' hc' => by
      refine disjoint_left.mpr fun e heM' heN' => ?_
      rcases mem_insert.mp heM' with rfl | heM₁
      · exact huw_free c' heN'
      · exact disjoint_left.mp (hV.pdisj c c' hc'.symm) (mem_erase.mp heM₁).2 heN'
    have hsame : ∀ c' ∈ S, c' ≠ c → N' c' = N c' := fun c' _ hne => Function.update_of_ne hne M' N
    have hlt : scoreOn D need N < scoreOn D need N' := by
      refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt ?_ ?_
      · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) =
            degN N u + (if matchedIn M' u then 1 else 0) := degN_update N c M' u
        have h2 : matchedIn M' u := (matchedIn_insert_pair M₁ u w u).mpr (Or.inr (Or.inl rfl))
        rw [if_neg hu_unm, if_pos h2] at hd; omega
      · intro v hvD hvu
        have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) =
            degN N v + (if matchedIn M' v then 1 else 0) := degN_update N c M' v
        have hm₁ := matchedIn_erase_pair (hV.matchAt c) hwz v
        have hm' := matchedIn_insert_pair M₁ u w v
        by_cases hvz : v = z
        · subst hvz
          have hgt : need v < degN N v := by by_contra hle; exact hncrit ⟨hvD, by omega⟩
          have h1 : matchedIn (N c) v := ⟨{w, v}, hwz, mem_insert_of_mem (mem_singleton_self _)⟩
          have h2 : ¬ matchedIn M' v := by
            rw [hm']; rintro (h | h | h)
            · exact (hm₁.mp h).2.2 rfl
            · exact hvu h
            · exact hzw h
          rw [if_pos h1, if_neg h2] at hd; omega
        · by_cases hvw : v = w
          · subst hvw
            have h2 : matchedIn M' v := hm'.mpr (Or.inr (Or.inr rfl))
            rw [if_pos hwm, if_pos h2] at hd; omega
          · have hiff : matchedIn M' v ↔ matchedIn (N c) v := by
              rw [hm', hm₁]
              constructor
              · rintro (⟨h, _, _⟩ | rfl | rfl)
                · exact h
                · exact (hvu rfl).elim
                · exact (hvw rfl).elim
              · intro h; exact Or.inl ⟨h, hvw, hvz⟩
            by_cases h1 : matchedIn (N c) v
            · rw [if_pos h1, if_pos (hiff.mpr h1)] at hd; omega
            · rw [if_neg h1, if_neg (mt hiff.mp h1)] at hd; omega
    have hle := hopt_s N' hV' hsame
    omega
  · exfalso
    let M' := insert ({u, w} : Finset (Fin 13)) (N c)
    let N' := Function.update N c M'
    have hM' : IsMatch L c3 c M' := isMatch_insert (hV.matchAt c) huwL2 huFc hwFc hu_unm hwm
    have hV' : ValidOn L c3 S N' := validOn_update hV hcS hM' fun c' hc' => by
      refine disjoint_left.mpr fun e heM' heN' => ?_
      rcases mem_insert.mp heM' with rfl | heNc
      · exact huw_free c' heN'
      · exact disjoint_left.mp (hV.pdisj c c' hc'.symm) heNc heN'
    have hsame : ∀ c' ∈ S, c' ≠ c → N' c' = N c' := fun c' _ hne => Function.update_of_ne hne M' N
    have hlt : scoreOn D need N < scoreOn D need N' := by
      refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt ?_ ?_
      · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) =
            degN N u + (if matchedIn M' u then 1 else 0) := degN_update N c M' u
        have h2 : matchedIn M' u := (matchedIn_insert_pair (N c) u w u).mpr (Or.inr (Or.inl rfl))
        rw [if_neg hu_unm, if_pos h2] at hd; omega
      · intro v _ _
        have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) =
            degN N v + (if matchedIn M' v then 1 else 0) := degN_update N c M' v
        have hmono : matchedIn (N c) v → matchedIn M' v := fun h =>
          (matchedIn_insert_pair (N c) u w v).mpr (Or.inl h)
        by_cases h1 : matchedIn (N c) v
        · rw [if_pos h1, if_pos (hmono h1)] at hd; omega
        · rw [if_neg h1] at hd; split_ifs at hd <;> omega
    have hle := hopt_s N' hV' hsame
    omega

/-- Universal Op Length-3 + Length-4: if `u ∈ D` has `degN N u < need u`, `u ∈ Fc c` is unmatched
in `N c`, `{w, z} ∈ N c` with `w ∈ N2 u ∩ Fc c`, `{u, w} ∉ ⋃ N`, and `y ∈ N2 z ∩ Fc c` with
`y ≠ u`, `y ≠ w`, `{z, y} ∉ ⋃ N`, then `y` is matched in `N c` to some `q ∈ Crit \ {u, z, w}`. -/
lemma op34_matched_crit {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {D : Finset (Fin 13)} {need : Fin 13 → ℕ}
    {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N)
    {c : Fin 7} (hcS : c ∈ S)
    (hopt_s : ∀ N', ValidOn L c3 S N' → (∀ c' ∈ S, c' ≠ c → N' c' = N c') →
      scoreOn D need N' ≤ scoreOn D need N)
    {u w z y : Fin 13} (huD : u ∈ D) (hu_lt : degN N u < need u)
    (huFc : u ∈ Fc L c3 c) (hu_unm : ¬ matchedIn (N c) u)
    (hwN2 : w ∈ N2 L u) (hwFc : w ∈ Fc L c3 c)
    (huw_free : ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c')
    (hwz : ({w, z} : Finset (Fin 13)) ∈ N c)
    (hyN2 : y ∈ N2 L z) (hyFc : y ∈ Fc L c3 c)
    (hyu : y ≠ u) (hyw : y ≠ w)
    (hzy_free : ∀ c' : Fin 7, ({z, y} : Finset (Fin 13)) ∉ N c') :
    ∃ q, q ≠ u ∧ q ≠ z ∧ q ≠ w ∧ q ≠ y ∧ ({y, q} : Finset (Fin 13)) ∈ N c ∧ isCrit D need N q := by
  have huwL2 : ({u, w} : Finset (Fin 13)) ∈ L2 L := (mem_filter.mp hwN2).2
  have hzyL2 : ({z, y} : Finset (Fin 13)) ∈ L2 L := (mem_filter.mp hyN2).2
  have hwu : w ≠ u := mem_N2_ne L hwN2
  have hyz : y ≠ z := mem_N2_ne L hyN2
  have hzu : z ≠ u := fun h => hu_unm ⟨{w, z}, hwz, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hzw : z ≠ w := by
    intro h; subst h
    have hc := (mem_filter.mp ((hV.matchAt c).sub hwz)).2; simp at hc
  have hzFc : z ∈ Fc L c3 c := (hV.matchAt c).inFc _ hwz (mem_insert_of_mem (mem_singleton_self _))
  by_cases hym : matchedIn (N c) y
  · obtain ⟨q, hqy, hyq⟩ := partner_of_matched (hV.matchAt c) hym
    have hqu : q ≠ u := fun h => hu_unm ⟨{y, q}, hyq, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hne_edges : ({y, q} : Finset (Fin 13)) ≠ {w, z} := by
      intro h
      have hm : y ∈ ({w, z} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hm
      exact hm.elim hyw hyz
    have hqw : q ≠ w := fun h =>
      disjoint_left.mp ((hV.matchAt c).disj _ hyq _ hwz hne_edges)
        (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
    have hqz : q ≠ z := fun h =>
      disjoint_left.mp ((hV.matchAt c).disj _ hyq _ hwz hne_edges)
        (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
    refine ⟨q, hqu, hqz, hqw, hqy, hyq, ?_⟩
    by_contra hncrit
    let M₁ := (N c).erase {w, z}
    let M₂ := M₁.erase {y, q}
    let M₃ := insert ({u, w} : Finset (Fin 13)) M₂
    let M' := insert ({z, y} : Finset (Fin 13)) M₃
    let N' := Function.update N c M'
    have hM₁ : IsMatch L c3 c M₁ := isMatch_erase (hV.matchAt c) _
    have hyq₁ : ({y, q} : Finset (Fin 13)) ∈ M₁ := mem_erase.mpr ⟨hne_edges, hyq⟩
    have hM₂ : IsMatch L c3 c M₂ := isMatch_erase hM₁ _
    have hm₂ : ∀ v, matchedIn M₂ v ↔ matchedIn (N c) v ∧ v ≠ w ∧ v ≠ z ∧ v ≠ y ∧ v ≠ q := fun v => by
      rw [matchedIn_erase_pair hM₁ hyq₁ v, matchedIn_erase_pair (hV.matchAt c) hwz v]
      exact ⟨fun ⟨⟨h, h1, h2⟩, h3, h4⟩ => ⟨h, h1, h2, h3, h4⟩,
        fun ⟨h, h1, h2, h3, h4⟩ => ⟨⟨h, h1, h2⟩, h3, h4⟩⟩
    have hM₃ : IsMatch L c3 c M₃ := isMatch_insert hM₂ huwL2 huFc hwFc
      (by rw [hm₂]; intro h; exact hu_unm h.1) (by rw [hm₂]; intro h; exact h.2.1 rfl)
    have hM' : IsMatch L c3 c M' := isMatch_insert hM₃ hzyL2 hzFc hyFc
      (by rw [matchedIn_insert_pair, hm₂]; rintro (h | h | h); exact h.2.2.1 rfl; exact hzu h; exact hzw h)
      (by rw [matchedIn_insert_pair, hm₂]; rintro (h | h | h); exact h.2.2.2.1 rfl; exact hyu h; exact hyw h)
    have hV' : ValidOn L c3 S N' := validOn_update hV hcS hM' fun c' hc' => by
      refine disjoint_left.mpr fun e heM' heN' => ?_
      rcases mem_insert.mp heM' with rfl | heM₃
      · exact hzy_free c' heN'
      · rcases mem_insert.mp heM₃ with rfl | heM₂
        · exact huw_free c' heN'
        · exact disjoint_left.mp (hV.pdisj c c' hc'.symm) (mem_erase.mp (mem_erase.mp heM₂).2).2 heN'
    have hsame : ∀ c' ∈ S, c' ≠ c → N' c' = N c' := fun c' _ hne => Function.update_of_ne hne M' N
    have hm' : ∀ v, matchedIn M' v ↔
        (matchedIn (N c) v ∧ v ≠ w ∧ v ≠ z ∧ v ≠ y ∧ v ≠ q) ∨ v = u ∨ v = w ∨ v = z ∨ v = y := fun v => by
      rw [matchedIn_insert_pair, matchedIn_insert_pair, hm₂]
      constructor
      · rintro ((h | h | h) | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have hlt : scoreOn D need N < scoreOn D need N' := by
      refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt ?_ ?_
      · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) =
            degN N u + (if matchedIn M' u then 1 else 0) := degN_update N c M' u
        have h2 : matchedIn M' u := (hm' u).mpr (Or.inr (Or.inl rfl))
        rw [if_neg hu_unm, if_pos h2] at hd; omega
      · intro v hvD hvu
        have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) =
            degN N v + (if matchedIn M' v then 1 else 0) := degN_update N c M' v
        by_cases hvq : v = q
        · subst hvq
          have hgt : need v < degN N v := by by_contra hle; exact hncrit ⟨hvD, by omega⟩
          have h1 : matchedIn (N c) v := ⟨{y, v}, hyq, mem_insert_of_mem (mem_singleton_self _)⟩
          have h2 : ¬ matchedIn M' v := by
            rw [hm']; rintro (h | h | h | h | h)
            · exact h.2.2.2.2 rfl
            · exact hvu h
            · exact hqw h
            · exact hqz h
            · exact hqy h
          rw [if_pos h1, if_neg h2] at hd; omega
        · have hmono : matchedIn (N c) v → matchedIn M' v := fun h1 => by
            rw [hm']
            by_cases hvw : v = w; · exact Or.inr (Or.inr (Or.inl hvw))
            by_cases hvz : v = z; · exact Or.inr (Or.inr (Or.inr (Or.inl hvz)))
            by_cases hvy : v = y; · exact Or.inr (Or.inr (Or.inr (Or.inr hvy)))
            exact Or.inl ⟨h1, hvw, hvz, hvy, hvq⟩
          by_cases h1 : matchedIn (N c) v
          · rw [if_pos h1, if_pos (hmono h1)] at hd; omega
          · rw [if_neg h1] at hd; split_ifs at hd <;> omega
    have hle := hopt_s N' hV' hsame
    omega
  · exfalso
    let M₁ := (N c).erase {w, z}
    let M₂ := insert ({u, w} : Finset (Fin 13)) M₁
    let M' := insert ({z, y} : Finset (Fin 13)) M₂
    let N' := Function.update N c M'
    have hM₁ : IsMatch L c3 c M₁ := isMatch_erase (hV.matchAt c) _
    have hm₁ := matchedIn_erase_pair (hV.matchAt c) hwz
    have hM₂ : IsMatch L c3 c M₂ := isMatch_insert hM₁ huwL2 huFc hwFc
      (by rw [hm₁]; intro h; exact hu_unm h.1) (by rw [hm₁]; intro h; exact h.2.1 rfl)
    have hM' : IsMatch L c3 c M' := isMatch_insert hM₂ hzyL2 hzFc hyFc
      (by rw [matchedIn_insert_pair, hm₁]; rintro (h | h | h); exact h.2.2 rfl; exact hzu h; exact hzw h)
      (by rw [matchedIn_insert_pair, hm₁]; rintro (h | h | h); exact hym h.1; exact hyu h; exact hyw h)
    have hV' : ValidOn L c3 S N' := validOn_update hV hcS hM' fun c' hc' => by
      refine disjoint_left.mpr fun e heM' heN' => ?_
      rcases mem_insert.mp heM' with rfl | heM₂
      · exact hzy_free c' heN'
      · rcases mem_insert.mp heM₂ with rfl | heM₁
        · exact huw_free c' heN'
        · exact disjoint_left.mp (hV.pdisj c c' hc'.symm) (mem_erase.mp heM₁).2 heN'
    have hsame : ∀ c' ∈ S, c' ≠ c → N' c' = N c' := fun c' _ hne => Function.update_of_ne hne M' N
    have hm' : ∀ v, matchedIn M' v ↔ (matchedIn (N c) v ∧ v ≠ w ∧ v ≠ z) ∨ v = u ∨ v = w ∨ v = z ∨ v = y := fun v => by
      rw [matchedIn_insert_pair, matchedIn_insert_pair, hm₁]
      constructor
      · rintro ((h | h | h) | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    have hlt : scoreOn D need N < scoreOn D need N' := by
      refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt ?_ ?_
      · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) =
            degN N u + (if matchedIn M' u then 1 else 0) := degN_update N c M' u
        have h2 : matchedIn M' u := (hm' u).mpr (Or.inr (Or.inl rfl))
        rw [if_neg hu_unm, if_pos h2] at hd; omega
      · intro v _ _
        have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) =
            degN N v + (if matchedIn M' v then 1 else 0) := degN_update N c M' v
        have hmono : matchedIn (N c) v → matchedIn M' v := fun h1 => by
          rw [hm']
          by_cases hvw : v = w; · exact Or.inr (Or.inr (Or.inl hvw))
          by_cases hvz : v = z; · exact Or.inr (Or.inr (Or.inr (Or.inl hvz)))
          exact Or.inl ⟨h1, hvw, hvz⟩
        by_cases h1 : matchedIn (N c) v
        · rw [if_pos h1, if_pos (hmono h1)] at hd; omega
        · rw [if_neg h1] at hd; split_ifs at hd <;> omega
    have hle := hopt_s N' hV' hsame
    omega

/- ### Reusable neighbor-availability bounds -/

abbrev availN (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7)
    (N : Fin 7 → Finset (Finset (Fin 13))) (c : Fin 7) (v : Fin 13) : Finset (Fin 13) :=
  (N2 L v ∩ Fc L c3 c).filter fun w => ∀ c' : Fin 7, ({v, w} : Finset (Fin 13)) ∉ N c'

abbrev availNExcept (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7)
    (N : Fin 7 → Finset (Finset (Fin 13))) (c : Fin 7) (v : Fin 13) : Finset (Fin 13) :=
  (N2 L v ∩ Fc L c3 c).filter fun w => ∀ c' : Fin 7, c' ≠ c → ({v, w} : Finset (Fin 13)) ∉ N c'

lemma card_availN_ge {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N)
    (c : Fin 7) (v : Fin 13) :
    (N2 L v ∩ Fc L c3 c).card ≤ (availN L c3 N c v).card + degN N v := by
  have hpart := card_filter_add_card_filter_not (s := N2 L v ∩ Fc L c3 c)
    (fun w => ∀ c' : Fin 7, ({v, w} : Finset (Fin 13)) ∉ N c')
  have hle : ((N2 L v ∩ Fc L c3 c).filter fun w =>
      ¬ ∀ c' : Fin 7, ({v, w} : Finset (Fin 13)) ∉ N c').card ≤ degN N v := by
    have hex : ∀ w ∈ (N2 L v ∩ Fc L c3 c).filter (fun w =>
        ¬ ∀ c' : Fin 7, ({v, w} : Finset (Fin 13)) ∉ N c'),
        ∃ c' : Fin 7, ({v, w} : Finset (Fin 13)) ∈ N c' := by
      intro w hw
      have h := (mem_filter.mp hw).2
      push Not at h; exact h
    choose! f hf using hex
    refine card_le_card_of_injOn f (fun w hw => mem_filter.mpr
      ⟨mem_univ _, ⟨{v, w}, hf w hw, mem_insert_self _ _⟩⟩) ?_
    intro w₁ hw₁ w₂ hw₂ heq
    exact partner_unique (hV.matchAt (f w₁)) (hf w₁ hw₁) (heq ▸ hf w₂ hw₂)
  change (availN L c3 N c v).card + _ = _ at hpart
  omega

lemma card_availNExcept_ge {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N)
    (c : Fin 7) (v : Fin 13) :
    (N2 L v ∩ Fc L c3 c).card + (if matchedIn (N c) v then 1 else 0) ≤
      (availNExcept L c3 N c v).card + degN N v := by
  have hpart := card_filter_add_card_filter_not (s := N2 L v ∩ Fc L c3 c)
    (fun w => ∀ c' : Fin 7, c' ≠ c → ({v, w} : Finset (Fin 13)) ∉ N c')
  have hle : ((N2 L v ∩ Fc L c3 c).filter fun w =>
      ¬ ∀ c' : Fin 7, c' ≠ c → ({v, w} : Finset (Fin 13)) ∉ N c').card ≤
      ((univ.filter fun c' : Fin 7 => matchedIn (N c') v).erase c).card := by
    have hex : ∀ w ∈ (N2 L v ∩ Fc L c3 c).filter (fun w =>
        ¬ ∀ c' : Fin 7, c' ≠ c → ({v, w} : Finset (Fin 13)) ∉ N c'),
        ∃ c' : Fin 7, c' ≠ c ∧ ({v, w} : Finset (Fin 13)) ∈ N c' := by
      intro w hw
      have h := (mem_filter.mp hw).2
      push Not at h; exact h
    choose! f hf using hex
    refine card_le_card_of_injOn f (fun w hw => mem_erase.mpr
      ⟨(hf w hw).1, mem_filter.mpr ⟨mem_univ _, ⟨{v, w}, (hf w hw).2, mem_insert_self _ _⟩⟩⟩) ?_
    intro w₁ hw₁ w₂ hw₂ heq
    exact partner_unique (hV.matchAt (f w₁)) (hf w₁ hw₁).2 (heq ▸ (hf w₂ hw₂).2)
  have her : ((univ.filter fun c' : Fin 7 => matchedIn (N c') v).erase c).card +
      (if matchedIn (N c) v then 1 else 0) = degN N v := by
    by_cases hm : matchedIn (N c) v
    · have hcm : c ∈ univ.filter fun c' : Fin 7 => matchedIn (N c') v :=
        mem_filter.mpr ⟨mem_univ _, hm⟩
      rw [if_pos hm, card_erase_of_mem hcm]
      have := card_pos.mpr ⟨c, hcm⟩; dsimp only [degN]; omega
    · have hnot : c ∉ univ.filter fun c' : Fin 7 => matchedIn (N c') v :=
        fun h => hm (mem_filter.mp h).2
      rw [if_neg hm, erase_eq_of_notMem hnot]; dsimp only [degN]; omega
  change (availNExcept L c3 N c v).card + _ = _ at hpart
  omega

/- ### Part 1A: Pattern A big color (`|Fc c| = 13`) -/

lemma extend_big_13 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13)
    (hB1 : (BIG L c3).card = 1)
    (hB0 : ∀ c ∈ BIG L c3, (triplesOf L c3 c).card = 0)
    (N₀ : Fin 7 → Finset (Finset (Fin 13)))
    (hV₀ : ValidOn L c3 (SMALL L c3) N₀)
    (hcov₀ : ∀ v ∈ Dset L,
      (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v ≤ degN N₀ v) :
    ∃ N : Fin 7 → Finset (Finset (Fin 13)),
      ValidOn L c3 C6 N ∧
      ∀ v ∈ Dset L, 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) ≤ degN N v := by
  let D := Dset L
  let need : Fin 13 → ℕ := fun v =>
    if v ∈ D then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0
  obtain ⟨cstar, hcstar⟩ := card_eq_one.mp hB1
  have hcB : cstar ∈ BIG L c3 := by rw [hcstar]; exact mem_singleton_self cstar
  have hcC6 : cstar ∈ C6 := (mem_filter.mp hcB).1
  have hFc13 : (Fc L c3 cstar).card = 13 := by
    have h1 := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 hcC6
    rw [hB0 cstar hcB] at h1; omega
  have hFc_univ : Fc L c3 cstar = univ :=
    eq_univ_of_card _ (by rw [hFc13, Fintype.card_fin])
  have hbCount1 : ∀ v : Fin 13, bCount L c3 v = 1 := fun v => by
    dsimp only [bCount]
    rw [hcstar]
    have hm : cstar ∈ ({cstar} : Finset (Fin 7)).filter fun c => v ∈ Fc L c3 c :=
      mem_filter.mpr ⟨mem_singleton_self _, by rw [hFc_univ]; exact mem_univ v⟩
    have heq : ({cstar} : Finset (Fin 7)).filter (fun c => v ∈ Fc L c3 c) = {cstar} :=
      eq_of_subset_of_card_le (filter_subset _ _) (by
        have := card_pos.mpr ⟨cstar, hm⟩; rw [card_singleton]; omega)
    rw [heq, card_singleton]
  have hV₀C6 : ValidOn L c3 C6 N₀ :=
    { matchAt := hV₀.matchAt
      pdisj := hV₀.pdisj
      supp := fun c hc => hV₀.supp c (fun h => hc (mem_filter.mp h).1) }
  let P : (Fin 7 → Finset (Finset (Fin 13))) → Prop :=
    fun N => ValidOn L c3 C6 N ∧ ∀ c' : Fin 7, c' ≠ cstar → N c' = N₀ c'
  have hB : ∀ N, P N → totalEdges N ≤ 1000 := fun N hN =>
    (totalEdges_le_bound hN.1).trans (by
      have hL2 : (L2 L).card ≤ 78 := by
        have h1 : (L2 L).card ≤ ((univ : Finset (Fin 13)).powersetCard 2).card :=
          card_le_card fun e he => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp he).2⟩
        rw [card_powersetCard, card_univ, Fintype.card_fin] at h1
        exact h1
      omega)
  obtain ⟨N, ⟨hVN, hNsame⟩, hopt_s, _⟩ :=
    exists_opt_family D need P hB ⟨N₀, hV₀C6, fun _ _ => rfl⟩
  refine ⟨N, hVN, fun u huD => ?_⟩
  by_contra hlt
  push Not at hlt
  have hneedu : need u = 2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0) := if_pos huD
  have hu_lt : degN N u < need u := by omega
  have hN₀cstar : N₀ cstar = ∅ := hV₀.supp cstar (by
    intro hS
    have h2 := (mem_filter.mp hS).2
    have h0 := hB0 cstar hcB
    omega)
  have hdeg_rel : degN N u = degN N₀ u + (if matchedIn (N cstar) u then 1 else 0) := by
    have hupd : N = Function.update N₀ cstar (N cstar) := by
      ext c'
      by_cases hc' : c' = cstar
      · subst hc'; simp
      · rw [Function.update_of_ne hc', hNsame c' hc']
    have hd := degN_update N₀ cstar (N cstar) u
    rw [← hupd, hN₀cstar] at hd
    have hnot : ¬ matchedIn (∅ : Finset (Finset (Fin 13))) u := by simp [matchedIn]
    rw [if_neg hnot] at hd; omega
  have hcov_u := hcov₀ u huD
  rw [hbCount1 u] at hcov_u
  have hu_unm : ¬ matchedIn (N cstar) u := by
    intro hm; rw [if_pos hm] at hdeg_rel; omega
  have hRu6 : 6 ≤ (availN L c3 N cstar u).card := by
    have h1 := card_availN_ge hVN cstar u
    have h2 := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 u
    have h3 : N2 L u ∩ Fc L c3 cstar = N2 L u := by rw [hFc_univ, inter_univ]
    rw [h3] at h1
    have hd3 := hdeg u
    dsimp only [defV] at hneedu
    split_ifs at h2 hneedu <;> omega
  have hopt_c : ∀ N', ValidOn L c3 C6 N' → (∀ c' ∈ C6, c' ≠ cstar → N' c' = N c') →
      scoreOn D need N' ≤ scoreOn D need N := fun N' hV' hsame' => by
    refine hopt_s N' ⟨hV', fun c' hc' => ?_⟩
    by_cases hc6' : c' ∈ C6
    · exact (hsame' c' hc6' hc').trans (hNsame c' hc')
    · rw [hV'.supp c' hc6', hV₀C6.supp c' hc6']
  have hex : ∀ w ∈ availN L c3 N cstar u,
      ∃ z ∈ D.erase u, ({w, z} : Finset (Fin 13)) ∈ N cstar := by
    intro w hw
    have hwN2 := (mem_inter.mp (mem_filter.mp hw).1).1
    have hwFc := (mem_inter.mp (mem_filter.mp hw).1).2
    have hfree := (mem_filter.mp hw).2
    obtain ⟨z, hzu, _, hwz, hzcrit⟩ := op12_matched_crit hVN hcC6 hopt_c huD hu_lt
      (by rw [hFc_univ]; exact mem_univ u) hu_unm hwN2 hwFc hfree
    exact ⟨z, mem_erase.mpr ⟨hzu, hzcrit.1⟩, hwz⟩
  choose! f hf using hex
  have hinj : (availN L c3 N cstar u).card ≤ (D.erase u).card := by
    refine card_le_card_of_injOn f (fun w hw => (hf w hw).1) ?_
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 : ({f w₁, w₁} : Finset (Fin 13)) ∈ N cstar := by rw [pair_comm]; exact (hf w₁ hw₁).2
    have h2 : ({f w₁, w₂} : Finset (Fin 13)) ∈ N cstar := by
      rw [pair_comm, heq]; exact (hf w₂ hw₂).2
    exact partner_unique (hVN.matchAt cstar) h1 h2
  have hD5 := card_Dset_le_five L b₁ hL3 hb₁L hb₁4 hb3 hdeg
  have hDe : (D.erase u).card ≤ 4 := by
    rw [card_erase_of_mem huD]; omega
  omega

/- ### Part 1B: Pattern B two big colors (`|Fc c₁| = |Fc c₂| = 10`) -/

lemma card_availNExcept_big10 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13)
    {S : Finset (Fin 7)} {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N)
    {c : Fin 7} (hcC6 : c ∈ C6) (hct1 : (triplesOf L c3 c).card = 1)
    {v : Fin 13} (hvD : v ∈ Dset L)
    (hv_lt : degN N v < (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) +
      (if matchedIn (N c) v then 1 else 0)) :
    (if v ∈ b₁ ∧ v ≠ s then 3 else 4) ≤ (availNExcept L c3 N c v).card := by
  have hFc10 : (Fc L c3 c).card = 10 := by
    have h1 := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 hcC6
    omega
  have h1 := card_availNExcept_ge hV c v
  have h2 := card_N2_inter_Fc_ge L c3 v c
  have h3 := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 v
  have hd3 := hdeg v
  have hv2 := (mem_filter.mp hvD).2
  dsimp only [defV] at hv_lt
  by_cases hvb : v ∈ b₁ <;> by_cases hvs : v = s
  · rw [if_pos hvb] at h3
    rw [if_pos ⟨hvs, hvb⟩] at hv_lt
    rw [if_neg (fun h => h.2 hvs)]
    omega
  · rw [if_pos hvb] at h3
    rw [if_neg (fun h => hvs h.1)] at hv_lt
    rw [if_pos ⟨hvb, hvs⟩]
    omega
  · rw [if_neg hvb] at h3
    rw [if_neg (fun h => hvb h.2)] at hv_lt
    rw [if_neg (fun h => hvb h.1)]
    omega
  · rw [if_neg hvb] at h3
    rw [if_neg (fun h => hvb h.2)] at hv_lt
    rw [if_neg (fun h => hvb h.1)]
    omega

/-- Helper: in `extend_two_big_10`, `|Crit_c.erase u| ≤ 3` is impossible. -/
lemma big10_no_crit_le3 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13) (hs_b1 : (b₁ ∩ Dset L).Nonempty → s ∈ b₁)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 C6 N)
    {c : Fin 7} (hcC6 : c ∈ C6) (hct1 : (triplesOf L c3 c).card = 1)
    (hopt_c : ∀ N', ValidOn L c3 C6 N' → (∀ c' ∈ C6, c' ≠ c → N' c' = N c') →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N' ≤
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N)
    {u : Fin 13} (huD : u ∈ Dset L)
    (hu_lt : degN N u < 2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0))
    (huFc : u ∈ Fc L c3 c) (hu_unm : ¬ matchedIn (N c) u)
    (hcrit_le : (((Dset L).erase u).filter fun z =>
      matchedIn (N c) z ∧ degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0)).card ≤ 3) :
    False := by
  let D := Dset L
  let need : Fin 13 → ℕ := fun v =>
    if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0
  let Cset := ((Dset L).erase u).filter fun z => matchedIn (N c) z ∧ degN N z ≤ need z
  have hCset_le : Cset.card ≤ 3 := by
    refine le_trans (card_le_card fun z hz => ?_) hcrit_le
    simp only [Cset, mem_filter, mem_erase, need] at hz ⊢
    rw [if_pos hz.1.2] at hz
    exact hz
  have hu_lt' : degN N u < need u := by
    change degN N u < if u ∈ Dset L then 2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0) else 0
    rw [if_pos huD]; exact hu_lt
  have hRu_ge := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
    hVN hcC6 hct1 huD (by rw [if_neg hu_unm]; omega)
  have hRu_eq : availNExcept L c3 N c u = availN L c3 N c u := by
    ext w; simp only [availNExcept, availN, mem_filter]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun c' hc' => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun c' _ => h2 c'⟩⟩
    by_cases hcc : c' = c
    · subst hcc; exact hu_unm ⟨{u, w}, hc', mem_insert_self _ _⟩
    · exact h2 c' hcc hc'
  -- Every w ∈ Rc u is matched in N c to some z ∈ Cset.
  have hex : ∀ w ∈ availNExcept L c3 N c u, ∃ z ∈ Cset, ({w, z} : Finset (Fin 13)) ∈ N c := by
    intro w hw
    rw [hRu_eq] at hw
    have hwN2 := (mem_inter.mp (mem_filter.mp hw).1).1
    have hwFc := (mem_inter.mp (mem_filter.mp hw).1).2
    have hfree := (mem_filter.mp hw).2
    obtain ⟨z, hzu, _, hwz, hzcrit⟩ := op12_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm hwN2 hwFc hfree
    exact ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hzu, hzcrit.1⟩,
      ⟨{w, z}, hwz, mem_insert_of_mem (mem_singleton_self _)⟩, hzcrit.2⟩, hwz⟩
  choose! f hf using hex
  have hinj : (availNExcept L c3 N c u).card ≤ Cset.card := by
    refine card_le_card_of_injOn f (fun w hw => (hf w hw).1) ?_
    intro w₁ hw₁ w₂ hw₂ heq
    exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hf w₁ hw₁).2)
      (by rw [pair_comm, heq]; exact (hf w₂ hw₂).2)
  have hu_b1ns : u ∈ b₁ ∧ u ≠ s := by
    by_contra h; rw [if_neg h] at hRu_ge; omega
  have hRu3 : (availNExcept L c3 N c u).card = 3 := by
    rw [if_pos hu_b1ns] at hRu_ge; omega
  have hCset3 : Cset.card = 3 := by omega
  -- So f maps availNExcept u bijectively onto Cset!
  have hsurj : ∀ z ∈ Cset, ∃ w ∈ availNExcept L c3 N c u, ({w, z} : Finset (Fin 13)) ∈ N c := by
    have himg : (availNExcept L c3 N c u).image f = Cset := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun w hw => (hf w hw).1) ?_
      rw [card_image_of_injOn]
      · omega
      · intro w₁ hw₁ w₂ hw₂ heq
        exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hf w₁ hw₁).2)
          (by rw [pair_comm, heq]; exact (hf w₂ hw₂).2)
    intro z hz
    rw [← himg, mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, hw, (hf w hw).2⟩
  -- Every z ∈ Cset also has |availNExcept z| ≤ 3, forcing z ∈ b₁ ∧ z ≠ s!
  have hCset_b1 : ∀ z ∈ Cset, z ∈ b₁ ∧ z ≠ s := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hsurj z hz
    have hzD : z ∈ D := (mem_erase.mp (mem_filter.mp hz).1).2
    have hz_m : matchedIn (N c) z := (mem_filter.mp hz).2.1
    have hz_le : degN N z ≤ need z := (mem_filter.mp hz).2.2
    have hRz_ge := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
      hVN hcC6 hct1 hzD (by
        rw [if_pos hz_m]
        have hz_le' : degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0) := by
          change degN N z ≤ if z ∈ Dset L then _ else 0 at hz_le
          rwa [if_pos hzD] at hz_le
        omega)
    -- Bound |availNExcept z| ≤ 3 via op34_matched_crit!
    have hw_free : ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c' := by
      rw [hRu_eq] at hw; exact (mem_filter.mp hw).2
    have hwN2 : w ∈ N2 L u := (mem_inter.mp (mem_filter.mp hw).1).1
    have hwFc : w ∈ Fc L c3 c := (mem_inter.mp (mem_filter.mp hw).1).2
    have hRz_le3 : (availNExcept L c3 N c z).card ≤ 3 := by
      -- For every y ∈ ((availNExcept z).erase w).erase u, op34 maps y injectively into (Cset.erase z).erase w!
      have hex_y : ∀ y ∈ ((availNExcept L c3 N c z).erase w).erase u,
          ∃ q ∈ (Cset.erase z).erase w, ({y, q} : Finset (Fin 13)) ∈ N c := by
        intro y hy
        have hyu : y ≠ u := (mem_erase.mp hy).1
        have hyw : y ≠ w := (mem_erase.mp (mem_erase.mp hy).2).1
        have hyR : y ∈ availNExcept L c3 N c z := (mem_erase.mp (mem_erase.mp hy).2).2
        have hyN2 : y ∈ N2 L z := (mem_inter.mp (mem_filter.mp hyR).1).1
        have hyFc : y ∈ Fc L c3 c := (mem_inter.mp (mem_filter.mp hyR).1).2
        have hy_free : ∀ c' : Fin 7, ({z, y} : Finset (Fin 13)) ∉ N c' := fun c' hc' => by
          by_cases hcc : c' = c
          · rw [hcc] at hc'
            have h1 : ({z, w} : Finset (Fin 13)) ∈ N c := by rw [pair_comm]; exact hwz
            exact hyw (partner_unique (hVN.matchAt c) hc' h1)
          · exact (mem_filter.mp hyR).2 c' hcc hc'
        obtain ⟨q, hqu, hqz, hqw, _, hyq, hqcrit⟩ :=
          op34_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm hwN2 hwFc hw_free hwz
            hyN2 hyFc hyu hyw hy_free
        exact ⟨q, mem_erase.mpr ⟨hqw, mem_erase.mpr ⟨hqz, mem_filter.mpr
          ⟨mem_erase.mpr ⟨hqu, hqcrit.1⟩,
           ⟨{y, q}, hyq, mem_insert_of_mem (mem_singleton_self _)⟩, hqcrit.2⟩⟩⟩, hyq⟩
      choose! g hg using hex_y
      have hinj_y : (((availNExcept L c3 N c z).erase w).erase u).card ≤
          ((Cset.erase z).erase w).card := by
        refine card_le_card_of_injOn g (fun y hy => (hg y hy).1) ?_
        intro y₁ hy₁ y₂ hy₂ heq
        exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hg y₁ hy₁).2)
          (by rw [pair_comm, heq]; exact (hg y₂ hy₂).2)
      by_cases hwC : w ∈ Cset
      · have hne_wz : w ≠ z := by
          intro h; subst h
          have hc := (mem_filter.mp ((hVN.matchAt c).sub hwz)).2; simp at hc
        have hCe : ((Cset.erase z).erase w).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hne_wz, hwC⟩), card_erase_of_mem hz, hCset3]
        have hdrop1 : (availNExcept L c3 N c z).card - 1 ≤ ((availNExcept L c3 N c z).erase w).card :=
          Nat.sub_le_of_le_add (by
            by_cases hm : w ∈ availNExcept L c3 N c z
            · rw [card_erase_of_mem hm]; have := card_pos.mpr ⟨w, hm⟩; omega
            · rw [erase_eq_of_notMem hm]; omega)
        have hdrop2 : ((availNExcept L c3 N c z).erase w).card - 1 ≤
            (((availNExcept L c3 N c z).erase w).erase u).card :=
          Nat.sub_le_of_le_add (by
            by_cases hm : u ∈ (availNExcept L c3 N c z).erase w
            · rw [card_erase_of_mem hm]; have := card_pos.mpr ⟨u, hm⟩; omega
            · rw [erase_eq_of_notMem hm]; omega)
        omega
      · -- w ∉ Cset, so u ∉ availNExcept z! (Else z ∈ availN u forces w ∈ Cset via op12!)
        have hu_not : u ∉ availNExcept L c3 N c z := by
          intro huRz
          have hzN2u : z ∈ N2 L u := mem_N2_symm L (mem_inter.mp (mem_filter.mp huRz).1).1
          have hzFcu : z ∈ Fc L c3 c := (hVN.matchAt c).inFc _ hwz (mem_insert_of_mem (mem_singleton_self _))
          have huz_free : ∀ c' : Fin 7, ({u, z} : Finset (Fin 13)) ∉ N c' := fun c' hc' => by
            by_cases hcc : c' = c
            · subst hcc; exact hu_unm ⟨{u, z}, hc', mem_insert_self _ _⟩
            · exact (mem_filter.mp huRz).2 c' hcc (by rw [pair_comm]; exact hc')
          obtain ⟨q, hqu, _, hzq, hqcrit⟩ :=
            op12_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm hzN2u hzFcu huz_free
          have hqw : q = w := partner_unique (hVN.matchAt c) hzq (by rw [pair_comm]; exact hwz)
          rw [hqw] at hqu hqcrit
          exact hwC (mem_filter.mpr ⟨mem_erase.mpr ⟨hqu, hqcrit.1⟩,
            ⟨{w, z}, hwz, mem_insert_self _ _⟩, hqcrit.2⟩)
        have heq_er : ((availNExcept L c3 N c z).erase w).erase u = (availNExcept L c3 N c z).erase w :=
          erase_eq_of_notMem (fun h => hu_not (mem_erase.mp h).2)
        have hCe : ((Cset.erase z).erase w).card = 2 := by
          rw [erase_eq_of_notMem (fun h => hwC (mem_erase.mp h).2), card_erase_of_mem hz, hCset3]
        rw [heq_er, hCe] at hinj_y
        by_cases hm : w ∈ availNExcept L c3 N c z
        · rw [card_erase_of_mem hm] at hinj_y; have := card_pos.mpr ⟨w, hm⟩; omega
        · rw [erase_eq_of_notMem hm] at hinj_y; omega
    by_contra h; rw [if_neg h] at hRz_ge; omega
  -- Now insert u Cset ⊆ b₁.erase s has card 4 ≤ 3, contradiction!
  have hsub : insert u Cset ⊆ b₁.erase s := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hvC
    · exact mem_erase.mpr ⟨hu_b1ns.2, hu_b1ns.1⟩
    · exact mem_erase.mpr ⟨(hCset_b1 v hvC).2, (hCset_b1 v hvC).1⟩
  have hu_notC : u ∉ Cset := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  have hs_in : s ∈ b₁ := hs_b1 ⟨u, mem_inter.mpr ⟨hu_b1ns.1, huD⟩⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hu_notC, hCset3, card_erase_of_mem hs_in, hb₁4] at h1
  omega

lemma all_d3_eq_two_of_card_D5 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (hD5 : (Dset L).card = 5) :
    ∀ v ∈ Dset L, d3 L v = 2 := by
  intro v hv
  have hsum := sum_defV_eq L b₁ hL3 hb₁L hb₁4 hb3 hdeg
  rw [← add_sum_erase _ _ hv] at hsum
  have hrest : ((Dset L).erase v).card ≤ ∑ w ∈ (Dset L).erase v, defV L w := by
    calc ((Dset L).erase v).card = ∑ _w ∈ (Dset L).erase v, 1 := by simp
      _ ≤ ∑ w ∈ (Dset L).erase v, defV L w := sum_le_sum fun w hw => by
          have := (mem_filter.mp (mem_erase.mp hw).2).2; dsimp [defV]; omega
  rw [card_erase_of_mem hv, hD5] at hrest
  have hv2 := (mem_filter.mp hv).2
  change (3 - d3 L v) + ∑ w ∈ (Dset L).erase v, defV L w = 5 at hsum
  omega

/-- Helper for `extend_two_big_10` when `|D| = 5`, `D ⊆ Fc c`, and `M_in.card = 2`
(all 4 vertices of `D \ {u}` are matched inside `D \ {u}` in `N c`). -/
lemma big10_no_r2 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 C6 N)
    {c : Fin 7} (hcC6 : c ∈ C6) (hct1 : (triplesOf L c3 c).card = 1)
    (hopt_c : ∀ N', ValidOn L c3 C6 N' → (∀ c' ∈ C6, c' ≠ c → N' c' = N c') →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N' ≤
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N)
    (hopt_m : ∀ N', ValidOn L c3 C6 N' → (∀ c' ∈ C6, c' ≠ c → N' c' = N c') →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N' =
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N →
      totalEdges N ≤ totalEdges N')
    {u : Fin 13} (huD : u ∈ Dset L)
    (hu_lt : degN N u < 2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0))
    (huFc : u ∈ Fc L c3 c) (hu_unm : ¬ matchedIn (N c) u)
    (hD5 : (Dset L).card = 5) (hDFc : Dset L ⊆ Fc L c3 c)
    (hDz : ∀ z ∈ (Dset L).erase u, matchedIn (N c) z ∧
      degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0))
    (hr2 : ∀ e ∈ N c, e ⊆ (Dset L).erase u) :
    False := by
  let D := Dset L
  let need : Fin 13 → ℕ := fun v =>
    if v ∈ D then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0
  have hd3_2 := all_d3_eq_two_of_card_D5 L b₁ hL3 hb₁L hb₁4 hb3 hdeg hD5
  have hFc10 : (Fc L c3 c).card = 10 := by
    have := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 hcC6; omega
  have hu_lt' : degN N u < need u := by
    change degN N u < if u ∈ D then _ else 0; rw [if_pos huD]; exact hu_lt
  have hRu_eq : availNExcept L c3 N c u = availN L c3 N c u := by
    ext w; simp only [availNExcept, availN, mem_filter]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun c' hc' => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun c' _ => h2 c'⟩⟩
    by_cases hcc : c' = c
    · rw [hcc] at hc'; exact hu_unm ⟨{u, w}, hc', mem_insert_self _ _⟩
    · exact h2 c' hcc hc'
  have hRu_sub : availNExcept L c3 N c u ⊆ D.erase u := by
    intro w hw
    rw [hRu_eq] at hw
    obtain ⟨z, _, _, hwz, _⟩ := op12_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
      (mem_inter.mp (mem_filter.mp hw).1).1 (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
    exact hr2 {w, z} hwz (mem_insert_self _ _)
  -- Any z ∈ D.erase u whose partner w in N c lies in availNExcept u has availNExcept z ⊆ D.erase z!
  have hRz_sub : ∀ {w z : Fin 13}, w ∈ availNExcept L c3 N c u →
      ({w, z} : Finset (Fin 13)) ∈ N c → availNExcept L c3 N c z ⊆ D.erase z := by
    intro w z hw hwz y hy
    have hyN2 := (mem_inter.mp (mem_filter.mp hy).1).1
    have hyFc := (mem_inter.mp (mem_filter.mp hy).1).2
    have hyz : y ≠ z := mem_N2_ne L hyN2
    by_cases hyu : y = u
    · exact mem_erase.mpr ⟨hyz, hyu ▸ huD⟩
    · by_cases hyw : y = w
      · exact mem_erase.mpr ⟨hyz, hyw ▸ (mem_erase.mp (hRu_sub hw)).2⟩
      · have hw_free : ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c' := by
          rw [hRu_eq] at hw; exact (mem_filter.mp hw).2
        have hzy_free : ∀ c' : Fin 7, ({z, y} : Finset (Fin 13)) ∉ N c' := fun c' hc' => by
          by_cases hcc : c' = c
          · rw [hcc] at hc'
            exact hyw (partner_unique (hVN.matchAt c) hc' (by rw [pair_comm]; exact hwz))
          · exact (mem_filter.mp hy).2 c' hcc hc'
        obtain ⟨q, _, _, _, _, hyq, _⟩ := op34_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
          (mem_inter.mp (mem_filter.mp hw).1).1 (mem_inter.mp (mem_filter.mp hw).1).2 hw_free hwz
          hyN2 hyFc hyu hyw hzy_free
        exact mem_erase.mpr ⟨hyz, (mem_erase.mp (hr2 {y, q} hyq (mem_insert_self _ _))).2⟩
  have hRu_ge := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
    hVN hcC6 hct1 huD (by rw [if_neg hu_unm]; omega)
  by_cases hRu4 : (availNExcept L c3 N c u).card = 4
  · -- All 4 vertices of D.erase u are in availNExcept u, so EVERY v ∈ D has availNExcept v ⊆ D.erase v!
    have hRu_eq_De : availNExcept L c3 N c u = D.erase u :=
      eq_of_subset_of_card_le hRu_sub (by rw [card_erase_of_mem huD, hD5]; omega)
    have hall_sub : ∀ v ∈ D, availNExcept L c3 N c v ⊆ D.erase v := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu; exact hRu_sub
      · obtain ⟨w, _, hvw⟩ := partner_of_matched (hVN.matchAt c) (hDz v (mem_erase.mpr ⟨hvu, hv⟩)).1
        have hwDe : w ∈ D.erase u := hr2 {v, w} hvw (mem_insert_of_mem (mem_singleton_self _))
        rw [← hRu_eq_De] at hwDe
        exact hRz_sub hwDe (by rw [pair_comm]; exact hvw)
    have hall_ge : ∀ v ∈ D, (if v ∈ b₁ ∧ v ≠ s then 3 else 4) ≤ (availNExcept L c3 N c v).card := by
      intro v hv
      by_cases hvu : v = u
      · subst hvu; exact hRu_ge
      · have h1 := hDz v (mem_erase.mpr ⟨hvu, hv⟩)
        exact card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
          hVN hcC6 hct1 hv (by rw [if_pos h1.1]; omega)
    -- Every vertex of D \ {v} when v ∉ b₁ ∨ v = s is in availNExcept v (so in N2 v)!
    have hno_two_b1 : (b₁ ∩ D).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hne : (b₁ ∩ D).Nonempty := card_pos.mp (by omega)
      have hs_mem := hs_inD hne
      have hs_b1 : s ∈ b₁ := (mem_inter.mp hs_mem).1
      have hs_D : s ∈ D := (mem_inter.mp hs_mem).2
      have hcard_er : 0 < ((b₁ ∩ D).erase s).card := by
        have hs_mem' : s ∈ b₁ ∩ D := hs_mem
        rw [card_erase_of_mem hs_mem']
        omega
      obtain ⟨v, hv⟩ := card_pos.mp hcard_er
      have hvs : v ≠ s := (mem_erase.mp hv).1
      have hvb1 : v ∈ b₁ := (mem_inter.mp (mem_erase.mp hv).2).1
      have hvD : v ∈ D := (mem_inter.mp (mem_erase.mp hv).2).2
      have hv_not : v ∉ availNExcept L c3 N c s := fun h =>
        (mem_N2_iff_no_L3 L hsize hlin hcov).mp (mem_inter.mp (mem_filter.mp h).1).1 |>.2
          b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩) ⟨hs_b1, hvb1⟩
      have hsub_s : availNExcept L c3 N c s ⊆ (D.erase s).erase v := fun x hx =>
        mem_erase.mpr ⟨fun h => hv_not (h ▸ hx), hall_sub s hs_D hx⟩
      have hcs := card_le_card hsub_s
      rw [card_erase_of_mem (mem_erase.mpr ⟨hvs, hvD⟩), card_erase_of_mem hs_D, hD5] at hcs
      have hge_s := hall_ge s hs_D
      rw [if_neg (fun h => h.2 rfl)] at hge_s
      omega
    -- Therefore EVERY v ∈ D satisfies availNExcept v = D.erase v (since b₁ ∩ D ⊆ {s}, no v has v ∈ b₁ ∧ v ≠ s)!
    have hall_eq : ∀ v ∈ D, availNExcept L c3 N c v = D.erase v := fun v hv => by
      have hnot : ¬ (v ∈ b₁ ∧ v ≠ s) := fun ⟨hvb, hvs⟩ => by
        have hs_mem := hs_inD ⟨v, mem_inter.mpr ⟨hvb, hv⟩⟩
        have h2 : ({v, s} : Finset (Fin 13)) ⊆ b₁ ∩ D :=
          insert_subset (mem_inter.mpr ⟨hvb, hv⟩) (singleton_subset_iff.mpr hs_mem)
        have hc := card_le_card h2
        rw [card_pair hvs] at hc; omega
      have hge := hall_ge v hv
      rw [if_neg hnot] at hge
      exact eq_of_subset_of_card_le (hall_sub v hv) (by rw [card_erase_of_mem hv, hD5]; omega)
    -- So NO block of L3 can contain 2 distinct vertices of D!
    have hno_pair_L3 : ∀ b ∈ L3 L, (b ∩ D).card ≤ 1 := by
      intro b hb
      by_contra hgt
      push Not at hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hgt
      have hy_av : y ∈ availNExcept L c3 N c x := by
        rw [hall_eq x (mem_inter.mp hx).2]
        exact mem_erase.mpr ⟨hxy.symm, (mem_inter.mp hy).2⟩
      exact ((mem_N2_iff_no_L3 L hsize hlin hcov).mp
        (mem_inter.mp (mem_filter.mp hy_av).1).1).2 b hb ⟨(mem_inter.mp hx).1, (mem_inter.mp hy).1⟩
    -- Count triples in L3.erase b₁ hitting D!
    let Ufree := Fc L c3 c \ D
    have hUfree5 : Ufree.card = 5 := by
      rw [card_sdiff_of_subset hDFc, hFc10, hD5]
    by_cases hb1D : (b₁ ∩ D).card = 0
    · -- No vertex of D in b₁: each of 5 vertices of D has 2 distinct triples in L3.erase b₁,
      -- pairwise disjoint across vertices of D (by hno_pair_L3), AND disjoint from the triple of color c!
      let T_hit := ((L3 L).erase b₁).filter fun b => (b ∩ D).Nonempty
      have hT_cnt : T_hit.card = 10 := by
        have hfib : T_hit.card = ∑ v ∈ D, (((L3 L).erase b₁).filter fun b => v ∈ b).card := by
          have hpw : (D : Set (Fin 13)).PairwiseDisjoint
              (fun v => ((L3 L).erase b₁).filter fun b => v ∈ b) := by
            intro x hx y hy hxy
            refine disjoint_left.mpr fun b hbx hby => ?_
            have h1 := hno_pair_L3 b (mem_erase.mp (mem_filter.mp hbx).1).2
            have hsub : ({x, y} : Finset (Fin 13)) ⊆ b ∩ D :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp hbx).2, hx⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hby).2, hy⟩))
            have h2 := card_le_card hsub
            rw [card_pair hxy] at h2; omega
          have hun : D.biUnion (fun v => ((L3 L).erase b₁).filter fun b => v ∈ b) = T_hit := by
            ext b; simp only [T_hit, mem_biUnion, mem_filter, Finset.Nonempty, mem_inter]
            exact ⟨fun ⟨v, hvD, hb, hvb⟩ => ⟨hb, v, hvb, hvD⟩,
              fun ⟨hb, v, hvb, hvD⟩ => ⟨v, hvD, hb, hvb⟩⟩
          rw [← hun, card_biUnion hpw]
        rw [hfib]
        calc ∑ v ∈ D, (((L3 L).erase b₁).filter fun b => v ∈ b).card
            = ∑ _v ∈ D, 2 := sum_congr rfl fun v hv => by
              have hvb : v ∉ b₁ := fun h => by
                have := card_pos.mpr ⟨v, mem_inter.mpr ⟨h, hv⟩⟩; omega
              have heq : ((L3 L).erase b₁).filter (fun b => v ∈ b) = (L3 L).filter (fun b => v ∈ b) := by
                ext b; simp only [mem_filter, mem_erase]
                exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => hvb (he ▸ h.2), h.1⟩, h.2⟩⟩
              rw [heq]; exact hd3_2 v hv
          _ = 10 := by rw [sum_const, hD5]; norm_num
      obtain ⟨A, hA⟩ := card_eq_one.mp hct1
      have hAmem : A ∈ triplesOf L c3 c := by rw [hA]; exact mem_singleton_self A
      have hAc : c3 A = c := (mem_filter.mp hAmem).2
      have hA_neb1 : A.1 ≠ b₁ := by
        intro h
        have h4 : A.1.card = 4 := h ▸ hb₁4
        have h6 : c3 A = 6 := (hc6 A).mpr h4
        exact (mem_filter.mp hcC6).2 (hAc.symm.trans h6)
      have hA_in : A.1 ∈ (L3 L).erase b₁ := mem_erase.mpr ⟨hA_neb1, A.2⟩
      have hA_not : A.1 ∉ T_hit := by
        intro hmem
        obtain ⟨v, hv⟩ := (mem_filter.mp hmem).2
        have hvA := (mem_inter.mp hv).1
        have hvD := (mem_inter.mp hv).2
        have hvFc := hDFc hvD
        exact (mem_filter.mp hvFc).2 A hAc hvA
      have h11 : (insert A.1 T_hit).card ≤ ((L3 L).erase b₁).card :=
        card_le_card (insert_subset hA_in (filter_subset _ _))
      have hb₁L3 : b₁ ∈ L3 L := mem_filter.mpr ⟨hb₁L, by omega⟩
      rw [card_insert_of_notMem hA_not, hT_cnt, card_erase_of_mem hb₁L3, hL3] at h11
      omega
    · -- |b₁ ∩ D| = 1, so s ∈ b₁ ∩ D!
      -- Every v ∈ D has ALL its non-N2-neighbors inside Ufree (size 5) because every v ∈ D
      -- has availNExcept v = D.erase v (size 4), so ZERO availNExcept-neighbors in Ufree!
      -- Wait: for v ∈ D \ {s}, N2 v has card 8, so |univ.erase v \ N2 v| = 4 (ONLY 2 triples!).
      -- And deg_{N \ {c}}(v) ≤ 1! Since (Ufree ∩ availNExcept v) = ∅, at least 4 of 5 vertices of Ufree
      -- are non-N2-neighbors of v — i.e., ALL 4 non-N2-neighbors of v lie in Ufree!
      -- And for s ∈ b₁: deg_{N \ {c}}(s) = 0 (since need s = 1 and matchedIn = 1? Wait: if s = u, deg = 0!
      -- If s ≠ u, degN N s ≤ 1 and matchedIn (N c) s => deg_{N \ {c}}(s) = 0!).
      -- So ALL 5 non-N2-neighbors of s (b₁.erase s + T_s.erase s) lie in Ufree!
      have hne_b1D : (b₁ ∩ D).Nonempty := card_pos.mp (by omega)
      have hs_mem := hs_inD hne_b1D
      have hs_b1 : s ∈ b₁ := (mem_inter.mp hs_mem).1
      have hs_D : s ∈ D := (mem_inter.mp hs_mem).2
      -- Every block b ∈ L3 hitting D in v has b.erase v ⊆ Ufree!
      have h_in_Ufree : ∀ v ∈ D, ∀ b ∈ L3 L, v ∈ b → b.erase v ⊆ Ufree := by
        intro v hvD b hbL3 hvb
        -- Show (univ.erase v \ N2 L v) ⊆ Ufree!
        have hnon_sub : univ.erase v \ N2 L v ⊆ Ufree := by
          -- Count how many vertices of Ufree are in N2 L v \ availNExcept v (≤ deg_{N \ {c}}(v))
          have hdisj_U : Ufree ∩ availNExcept L c3 N c v = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro x hx
            have hxU := (mem_inter.mp hx).1
            have hxA := (mem_inter.mp hx).2
            rw [hall_eq v hvD] at hxA
            exact (mem_sdiff.mp hxU).2 (mem_erase.mp hxA).2
          have hU_N2 : (Ufree ∩ N2 L v).card ≤ degN N v - (if matchedIn (N c) v then 1 else 0) := by
            have hex_u : ∀ w ∈ Ufree ∩ N2 L v, ∃ c' : Fin 7, c' ≠ c ∧ ({v, w} : Finset (Fin 13)) ∈ N c' := by
              intro w hw
              by_contra hall_not
              push Not at hall_not
              have hwA : w ∈ availNExcept L c3 N c v :=
                mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hw).2, (mem_sdiff.mp (mem_inter.mp hw).1).1⟩, hall_not⟩
              have hmem : w ∈ Ufree ∩ availNExcept L c3 N c v :=
                mem_inter.mpr ⟨(mem_inter.mp hw).1, hwA⟩
              rw [hdisj_U] at hmem; simp at hmem
            choose! f hf using hex_u
            have hinj_u : (Ufree ∩ N2 L v).card ≤
                ((univ.filter fun c' : Fin 7 => matchedIn (N c') v).erase c).card := by
              refine card_le_card_of_injOn f (fun w hw => mem_erase.mpr
                ⟨(hf w hw).1, mem_filter.mpr ⟨mem_univ _, ⟨{v, w}, (hf w hw).2, mem_insert_self _ _⟩⟩⟩) ?_
              intro w₁ hw₁ w₂ hw₂ heq
              exact partner_unique (hVN.matchAt (f w₁)) (hf w₁ hw₁).2 (heq ▸ (hf w₂ hw₂).2)
            have her : ((univ.filter fun c' : Fin 7 => matchedIn (N c') v).erase c).card +
                (if matchedIn (N c) v then 1 else 0) = degN N v := by
              by_cases hm : matchedIn (N c) v
              · have hcm : c ∈ univ.filter fun c' : Fin 7 => matchedIn (N c') v :=
                  mem_filter.mpr ⟨mem_univ _, hm⟩
                rw [if_pos hm, card_erase_of_mem hcm]; have := card_pos.mpr ⟨c, hcm⟩; dsimp only [degN]; omega
              · have hnot : c ∉ univ.filter fun c' : Fin 7 => matchedIn (N c') v :=
                  fun h => hm (mem_filter.mp h).2
                rw [if_neg hm, erase_eq_of_notMem hnot]; dsimp only [degN]; omega
            omega
          have hU_non : (Ufree \ N2 L v).card = 5 - (Ufree ∩ N2 L v).card := by
            have := card_sdiff_add_card_inter Ufree (N2 L v); omega
          have hnon_card : (univ.erase v \ N2 L v).card = 12 - (N2 L v).card := by
            have hsubN : N2 L v ⊆ univ.erase v := fun w hw => mem_erase.mpr ⟨mem_N2_ne L hw, mem_univ _⟩
            rw [card_sdiff_of_subset hsubN, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
          have hN2f := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 v
          have hv2 := hd3_2 v hvD
          have hsub_tot : Ufree \ N2 L v ⊆ univ.erase v \ N2 L v :=
            sdiff_subset_sdiff (fun w hw => mem_erase.mpr ⟨fun h => (mem_sdiff.mp hw).2 (h ▸ hvD), mem_univ _⟩) Subset.rfl
          have hdeg_ex : degN N v - (if matchedIn (N c) v then 1 else 0) ≤
              (if v = s then 0 else 1) := by
            by_cases hvs : v = s
            · subst hvs
              by_cases hvu : v = u
              · subst hvu; rw [if_neg hu_unm]; rw [if_pos ⟨rfl, hs_b1⟩] at hu_lt; dsimp [defV] at hu_lt; omega
              · have h1 := hDz v (mem_erase.mpr ⟨hvu, hvD⟩)
                rw [if_pos h1.1]; rw [if_pos ⟨rfl, hs_b1⟩] at h1; dsimp [defV] at h1; omega
            · rw [if_neg hvs]
              have hvb : v ∉ b₁ := fun h => by
                have h2 : ({v, s} : Finset (Fin 13)) ⊆ b₁ ∩ D :=
                  insert_subset (mem_inter.mpr ⟨h, hvD⟩) (singleton_subset_iff.mpr hs_mem)
                have hc := card_le_card h2; rw [card_pair hvs] at hc; omega
              by_cases hvu : v = u
              · subst hvu; rw [if_neg hu_unm]; rw [if_neg (fun h => hvb h.2)] at hu_lt; dsimp [defV] at hu_lt; omega
              · have h1 := hDz v (mem_erase.mpr ⟨hvu, hvD⟩)
                rw [if_pos h1.1]; rw [if_neg (fun h => hvb h.2)] at h1; dsimp [defV] at h1; omega
          have heq_non : Ufree \ N2 L v = univ.erase v \ N2 L v := by
            refine eq_of_subset_of_card_le hsub_tot ?_
            by_cases hvs : v = s
            · subst hvs; rw [if_pos hs_b1] at hN2f; rw [if_pos rfl] at hdeg_ex; omega
            · have hvb : v ∉ b₁ := fun h => by
                have h2 : ({v, s} : Finset (Fin 13)) ⊆ b₁ ∩ D :=
                  insert_subset (mem_inter.mpr ⟨h, hvD⟩) (singleton_subset_iff.mpr hs_mem)
                have hc := card_le_card h2; rw [card_pair hvs] at hc; omega
              rw [if_neg hvb] at hN2f; rw [if_neg hvs] at hdeg_ex; omega
          rw [← heq_non]; exact sdiff_subset
        intro x hx
        apply hnon_sub
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, ?_⟩
        intro hxN2
        exact ((mem_N2_iff_no_L3 L hsize hlin hcov).mp hxN2).2 b hbL3 ⟨hvb, (mem_erase.mp hx).2⟩
      -- Now count ordered distinct pairs in Ufree (card 5 * 4 = 20) covered by blocks hitting D!
      let Blks := (L3 L).filter fun b => (b ∩ D).Nonempty
      let opairs : Finset (Fin 13) → Finset (Fin 13 × Fin 13) :=
        fun b => (b ∩ Ufree).offDiag
      have hpw_op : (Blks : Set (Finset (Fin 13))).PairwiseDisjoint opairs := by
        intro a ha b hb hne
        change Disjoint (opairs a) (opairs b)
        refine disjoint_left.mpr fun p hpa hpb => ?_
        have hpa' := mem_offDiag.mp hpa
        have hpb' := mem_offDiag.mp hpb
        have hsub : ({p.1, p.2} : Finset (Fin 13)) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp hpa'.1).1, (mem_inter.mp hpb'.1).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hpa'.2.1).1, (mem_inter.mp hpb'.2.1).1⟩))
        have hc := (card_le_card hsub).trans
          (hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
        rw [card_pair hpa'.2.2] at hc; omega
      have hsub_U : Blks.biUnion opairs ⊆ Ufree.offDiag := by
        intro p hp
        obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
        have h := mem_offDiag.mp hpb
        exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩
      have hle20 : ∑ b ∈ Blks, (opairs b).card ≤ 20 := by
        rw [← card_biUnion hpw_op]
        have h1 := card_le_card hsub_U
        rw [offDiag_card, hUfree5] at h1
        omega
      -- Compute ∑_{b ∈ Blks} (opairs b).card = 6 + 9 * 2 = 24!
      have hb₁Blks : b₁ ∈ Blks := mem_filter.mpr
        ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, ⟨s, mem_inter.mpr ⟨hs_b1, hs_D⟩⟩⟩
      have hBlks_card : Blks.card = 10 := by
        have hpwD : (D : Set (Fin 13)).PairwiseDisjoint (fun v => (L3 L).filter fun b => v ∈ b) := by
          intro x hx y hy hxy
          refine disjoint_left.mpr fun b hbx hby => ?_
          have h1 := hno_pair_L3 b (mem_filter.mp hbx).1
          have hsub : ({x, y} : Finset (Fin 13)) ⊆ b ∩ D :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp hbx).2, hx⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hby).2, hy⟩))
          have h2 := card_le_card hsub; rw [card_pair hxy] at h2; omega
        have hun : D.biUnion (fun v => (L3 L).filter fun b => v ∈ b) = Blks := by
          ext b; simp only [Blks, mem_biUnion, mem_filter, Finset.Nonempty, mem_inter]
          exact ⟨fun ⟨v, hvD, hb, hvb⟩ => ⟨hb, v, hvb, hvD⟩, fun ⟨hb, v, hvb, hvD⟩ => ⟨v, hvD, hb, hvb⟩⟩
        rw [← hun, card_biUnion hpwD]
        calc ∑ v ∈ D, ((L3 L).filter fun b => v ∈ b).card
            = ∑ _v ∈ D, 2 := sum_congr rfl fun v hv => hd3_2 v hv
          _ = 10 := by rw [sum_const, hD5]; norm_num
      have h_op_b : ∀ b ∈ Blks, (opairs b).card = (b.card - 1) * (b.card - 2) := by
        intro b hb
        obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
        have hsub : b.erase v ⊆ b ∩ Ufree := fun x hx =>
          mem_inter.mpr ⟨(mem_erase.mp hx).2, h_in_Ufree v (mem_inter.mp hv).2 b (mem_filter.mp hb).1 (mem_inter.mp hv).1 hx⟩
        have hsup : b ∩ Ufree ⊆ b.erase v := fun x hx =>
          mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_inter.mp hx).2).2 (h ▸ (mem_inter.mp hv).2), (mem_inter.mp hx).1⟩
        have heq : b ∩ Ufree = b.erase v := Subset.antisymm hsup hsub
        dsimp only [opairs]
        rw [heq, offDiag_card, card_erase_of_mem (mem_inter.mp hv).1]
        have h3 := (mem_filter.mp (mem_filter.mp hb).1).2
        have : (b.card - 1) * (b.card - 1) - (b.card - 1) = (b.card - 1) * (b.card - 2) := by
          rcases Nat.exists_eq_add_of_le h3 with ⟨k, hk⟩
          have h1 : b.card - 1 = k + 2 := by omega
          have h2 : b.card - 2 = k + 1 := by omega
          rw [h1, h2]
          have hmul : (k + 2) * (k + 2) = (k + 2) * (k + 1) + (k + 2) := by ring
          omega
        exact this
      rw [← add_sum_erase _ _ hb₁Blks] at hle20
      have hb₁_op : (opairs b₁).card = 6 := by rw [h_op_b b₁ hb₁Blks, hb₁4]
      have hrest_op : ∑ b ∈ Blks.erase b₁, (opairs b).card = 18 := by
        calc ∑ b ∈ Blks.erase b₁, (opairs b).card
            = ∑ _b ∈ Blks.erase b₁, 2 := sum_congr rfl fun b hb => by
              have hne := (mem_erase.mp hb).1
              have hbB := (mem_erase.mp hb).2
              have hge := (mem_filter.mp (mem_filter.mp hbB).1).2
              have hle := hb3 b (mem_filter.mp (mem_filter.mp hbB).1).1 hne
              have hc3 : b.card = 3 := by omega
              rw [h_op_b b hbB, hc3]
          _ = 18 := by rw [sum_const, card_erase_of_mem hb₁Blks, hBlks_card]; norm_num
      omega
  · -- |availNExcept u| = 3: so u ∈ b₁ ∧ u ≠ s, s ∈ D.erase u, s ∉ availNExcept u,
    -- hence availNExcept u = (D.erase u).erase s, so s's partner w in N c lies in availNExcept u!
    -- Therefore availNExcept s ⊆ (D.erase s).erase u (card 3), contradicting |availNExcept s| ≥ 4!
    have hRu_le4 : (availNExcept L c3 N c u).card ≤ 4 :=
      (card_le_card hRu_sub).trans (by rw [card_erase_of_mem huD, hD5])
    have hu_b1ns : u ∈ b₁ ∧ u ≠ s := by
      by_contra h; rw [if_neg h] at hRu_ge; omega
    have hRu3 : (availNExcept L c3 N c u).card = 3 := by
      rw [if_pos hu_b1ns] at hRu_ge; omega
    have hs_mem := hs_inD ⟨u, mem_inter.mpr ⟨hu_b1ns.1, huD⟩⟩
    have hs_b1 : s ∈ b₁ := (mem_inter.mp hs_mem).1
    have hs_D : s ∈ D := (mem_inter.mp hs_mem).2
    have hs_notRu : s ∉ availNExcept L c3 N c u := fun h =>
      ((mem_N2_iff_no_L3 L hsize hlin hcov).mp (mem_inter.mp (mem_filter.mp h).1).1).2
        b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩) ⟨hu_b1ns.1, hs_b1⟩
    have hRu_eq_Des : availNExcept L c3 N c u = (D.erase u).erase s :=
      eq_of_subset_of_card_le (fun w hw => mem_erase.mpr ⟨fun h => hs_notRu (h ▸ hw), hRu_sub hw⟩)
        (by rw [card_erase_of_mem (mem_erase.mpr ⟨hu_b1ns.2.symm, hs_D⟩), card_erase_of_mem huD, hD5, hRu3])
    obtain ⟨w, hws, hsw⟩ := partner_of_matched (hVN.matchAt c) (hDz s (mem_erase.mpr ⟨hu_b1ns.2.symm, hs_D⟩)).1
    have hwDe : w ∈ D.erase u := hr2 {s, w} hsw (mem_insert_of_mem (mem_singleton_self _))
    have hwRu : w ∈ availNExcept L c3 N c u := by
      rw [hRu_eq_Des]; exact mem_erase.mpr ⟨hws, hwDe⟩
    have hRs_sub : availNExcept L c3 N c s ⊆ (D.erase s).erase u := fun y hy => by
      have hyD := hRz_sub hwRu (by rw [pair_comm]; exact hsw) hy
      refine mem_erase.mpr ⟨fun hyu => ?_, hyD⟩
      exact ((mem_N2_iff_no_L3 L hsize hlin hcov).mp
        (mem_inter.mp (mem_filter.mp hy).1).1).2 b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩)
          ⟨hs_b1, hyu ▸ hu_b1ns.1⟩
    have hRs_le3 : (availNExcept L c3 N c s).card ≤ 3 :=
      (card_le_card hRs_sub).trans (by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hu_b1ns.2, huD⟩), card_erase_of_mem hs_D, hD5])
    have hRs_ge4 := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
      hVN hcC6 hct1 hs_D (by
        have h1 := hDz s (mem_erase.mpr ⟨hu_b1ns.2.symm, hs_D⟩)
        rw [if_pos h1.1]; omega)
    rw [if_neg (fun h => h.2 rfl)] at hRs_ge4
    omega

/-- Helper for `extend_two_big_10` when `|D| = 5`, `D ⊆ Fc c`, and `N c` has exactly 1 edge
`{z₁, z₂}` inside `D \ {u}` and 2 edges `{z₃, w₃}, {z₄, w₄}` leaving `D \ {u}`. -/
lemma big10_no_r1 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 C6 N)
    {c : Fin 7} (hcC6 : c ∈ C6) (hct1 : (triplesOf L c3 c).card = 1)
    (hopt_c : ∀ N', ValidOn L c3 C6 N' → (∀ c' ∈ C6, c' ≠ c → N' c' = N c') →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N' ≤
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N)
    {u z₁ z₂ z₃ z₄ w₃ w₄ : Fin 13}
    (huD : u ∈ Dset L)
    (hu_lt : degN N u < 2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0))
    (huFc : u ∈ Fc L c3 c) (hu_unm : ¬ matchedIn (N c) u)
    (_hD5 : (Dset L).card = 5)
    (hDz : ∀ z ∈ (Dset L).erase u, matchedIn (N c) z ∧
      degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0))
    (hDe_eq : (Dset L).erase u = {z₁, z₂, z₃, z₄})
    (h12 : z₁ ≠ z₂) (h34 : z₃ ≠ z₄)
    (h13 : z₁ ≠ z₃) (h14 : z₁ ≠ z₄) (h23 : z₂ ≠ z₃) (h24 : z₂ ≠ z₄)
    (hw3D : w₃ ∉ Dset L) (hw4D : w₄ ∉ Dset L)
    (hNc_eq : N c = {{z₁, z₂}, {z₃, w₃}, {z₄, w₄}}) :
    False := by
  let D := Dset L
  let need : Fin 13 → ℕ := fun v =>
    if v ∈ D then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0
  have hu_lt' : degN N u < need u := by
    change degN N u < if u ∈ D then _ else 0; rw [if_pos huD]; exact hu_lt
  have hz1De : z₁ ∈ D.erase u := by rw [hDe_eq]; simp
  have hz2De : z₂ ∈ D.erase u := by rw [hDe_eq]; simp
  have hz3De : z₃ ∈ D.erase u := by rw [hDe_eq]; simp
  have hz4De : z₄ ∈ D.erase u := by rw [hDe_eq]; simp
  have he12 : ({z₁, z₂} : Finset (Fin 13)) ∈ N c := by rw [hNc_eq]; simp
  have he33 : ({z₃, w₃} : Finset (Fin 13)) ∈ N c := by rw [hNc_eq]; simp
  have he44 : ({z₄, w₄} : Finset (Fin 13)) ∈ N c := by rw [hNc_eq]; simp
  have hw34 : w₃ ≠ w₄ := fun h => by
    have hne : ({z₃, w₃} : Finset (Fin 13)) ≠ {z₄, w₄} := by
      intro heq
      have hm : z₃ ∈ ({z₄, w₄} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hm
      exact hm.elim h34 (fun h' => hw4D (h' ▸ (mem_erase.mp hz3De).2))
    exact disjoint_left.mp ((hVN.matchAt c).disj _ he33 _ he44 hne)
      (mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hRu_eq : availNExcept L c3 N c u = availN L c3 N c u := by
    ext w; simp only [availNExcept, availN, mem_filter]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun c' hc' => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun c' _ => h2 c'⟩⟩
    by_cases hcc : c' = c
    · rw [hcc] at hc'; exact hu_unm ⟨{u, w}, hc', mem_insert_self _ _⟩
    · exact h2 c' hcc hc'
  -- Any w ∈ availNExcept u is matched to a crit vertex in N c, so w ∈ {z₁, z₂, w₃, w₄}!
  have hpartner_crit : ∀ {w z : Fin 13}, ({w, z} : Finset (Fin 13)) ∈ N c → z ∈ D →
      w ∈ ({z₁, z₂, w₃, w₄} : Finset (Fin 13)) := by
    intro w z hwz hzD
    rw [hNc_eq] at hwz
    simp only [mem_insert, mem_singleton] at hwz
    rcases hwz with h | h | h
    · have hm : w ∈ ({z₁, z₂} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    · have hmz : z ∈ ({z₃, w₃} : Finset (Fin 13)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hmz
      have hzz3 : z = z₃ := hmz.resolve_right (fun h' => hw3D (h' ▸ hzD))
      have hmw : w ∈ ({z₃, w₃} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hmw
      have hne_wz : w ≠ z := by
        intro heq; subst heq
        have hc := (mem_filter.mp ((hVN.matchAt c).sub (h ▸ he33))).2
        simp at hc
      have hww3 : w = w₃ := hmw.resolve_left (fun h' => hne_wz (h'.trans hzz3.symm))
      rw [hww3]; simp
    · have hmz : z ∈ ({z₄, w₄} : Finset (Fin 13)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at hmz
      have hzz4 : z = z₄ := hmz.resolve_right (fun h' => hw4D (h' ▸ hzD))
      have hmw : w ∈ ({z₄, w₄} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hmw
      have hne_wz : w ≠ z := by
        intro heq; subst heq
        have hc := (mem_filter.mp ((hVN.matchAt c).sub (h ▸ he44))).2
        simp at hc
      have hww4 : w = w₄ := hmw.resolve_left (fun h' => hne_wz (h'.trans hzz4.symm))
      rw [hww4]; simp
  have hRu_sub : availNExcept L c3 N c u ⊆ {z₁, z₂, w₃, w₄} := by
    intro w hw
    rw [hRu_eq] at hw
    obtain ⟨z, _, _, hwz, hzcrit⟩ := op12_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
      (mem_inter.mp (mem_filter.mp hw).1).1 (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
    exact hpartner_crit hwz hzcrit.1
  -- For any w ∈ availNExcept u with {w, z} ∈ N c, every y ∈ availNExcept z \ {u, w} lies in {z₁, z₂, w₃, w₄}!
  have hRz_sub : ∀ {w z : Fin 13}, w ∈ availNExcept L c3 N c u → ({w, z} : Finset (Fin 13)) ∈ N c →
      ∀ y ∈ availNExcept L c3 N c z, y ≠ u → y ≠ w → y ∈ ({z₁, z₂, w₃, w₄} : Finset (Fin 13)) := by
    intro w z hw hwz y hy hyu hyw
    have hw_free : ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c' := by
      rw [hRu_eq] at hw; exact (mem_filter.mp hw).2
    have hzy_free : ∀ c' : Fin 7, ({z, y} : Finset (Fin 13)) ∉ N c' := fun c' hc' => by
      by_cases hcc : c' = c
      · rw [hcc] at hc'
        exact hyw (partner_unique (hVN.matchAt c) hc' (by rw [pair_comm]; exact hwz))
      · exact (mem_filter.mp hy).2 c' hcc hc'
    obtain ⟨q, _, _, _, _, hyq, hqcrit⟩ := op34_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
      (mem_inter.mp (mem_filter.mp hw).1).1 (mem_inter.mp (mem_filter.mp hw).1).2 hw_free hwz
      (mem_inter.mp (mem_filter.mp hy).1).1 (mem_inter.mp (mem_filter.mp hy).1).2 hyu hyw hzy_free
    exact hpartner_crit hyq hqcrit.1
  -- Specifically: u ∉ availNExcept z₃ (else z₃ ∈ availN u => w₃ ∈ D, impossible!) and same for z₄!
  have hu_not_z3 : u ∉ availNExcept L c3 N c z₃ := fun h => by
    have hz3Ru : z₃ ∈ availNExcept L c3 N c u := by
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (mem_inter.mp (mem_filter.mp h).1).1,
        (hVN.matchAt c).inFc _ he33 (mem_insert_self _ _)⟩, fun c' hc' hmem => ?_⟩
      exact (mem_filter.mp h).2 c' hc' (by rw [pair_comm]; exact hmem)
    have hm := hRu_sub hz3Ru
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h' | h' | h' | h'
    · exact h13 h'.symm
    · exact h23 h'.symm
    · exact hw3D (h' ▸ (mem_erase.mp hz3De).2)
    · exact hw4D (h' ▸ (mem_erase.mp hz3De).2)
  have hu_not_z4 : u ∉ availNExcept L c3 N c z₄ := fun h => by
    have hz4Ru : z₄ ∈ availNExcept L c3 N c u := by
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (mem_inter.mp (mem_filter.mp h).1).1,
        (hVN.matchAt c).inFc _ he44 (mem_insert_self _ _)⟩, fun c' hc' hmem => ?_⟩
      exact (mem_filter.mp h).2 c' hc' (by rw [pair_comm]; exact hmem)
    have hm := hRu_sub hz4Ru
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h' | h' | h' | h'
    · exact h14 h'.symm
    · exact h24 h'.symm
    · exact hw3D (h' ▸ (mem_erase.mp hz4De).2)
    · exact hw4D (h' ▸ (mem_erase.mp hz4De).2)
  -- And if z₁ ∈ availNExcept u, then z₃, z₄ ∉ availNExcept z₂ (hence z₂ ∉ availNExcept z₃, z₄)!
  have h1_blocks_2 : z₁ ∈ availNExcept L c3 N c u →
      z₂ ∉ availNExcept L c3 N c z₃ ∧ z₂ ∉ availNExcept L c3 N c z₄ := fun hz1Ru => by
    constructor
    · intro hz2R3
      have hz3R2 : z₃ ∈ availNExcept L c3 N c z₂ :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (mem_inter.mp (mem_filter.mp hz2R3).1).1,
          (hVN.matchAt c).inFc _ he33 (mem_insert_self _ _)⟩, fun c' hc' hmem =>
            (mem_filter.mp hz2R3).2 c' hc' (by rw [pair_comm]; exact hmem)⟩
      have hm := hRz_sub hz1Ru he12 z₃ hz3R2 (mem_erase.mp hz3De).1 h13.symm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h' | h' | h'
      · exact h13 h'.symm
      · exact h23 h'.symm
      · exact hw3D (h' ▸ (mem_erase.mp hz3De).2)
      · exact hw4D (h' ▸ (mem_erase.mp hz3De).2)
    · intro hz2R4
      have hz4R2 : z₄ ∈ availNExcept L c3 N c z₂ :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (mem_inter.mp (mem_filter.mp hz2R4).1).1,
          (hVN.matchAt c).inFc _ he44 (mem_insert_self _ _)⟩, fun c' hc' hmem =>
            (mem_filter.mp hz2R4).2 c' hc' (by rw [pair_comm]; exact hmem)⟩
      have hm := hRz_sub hz1Ru he12 z₄ hz4R2 (mem_erase.mp hz4De).1 h14.symm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h' | h' | h'
      · exact h14 h'.symm
      · exact h24 h'.symm
      · exact hw3D (h' ▸ (mem_erase.mp hz4De).2)
      · exact hw4D (h' ▸ (mem_erase.mp hz4De).2)
  have h2_blocks_1 : z₂ ∈ availNExcept L c3 N c u →
      z₁ ∉ availNExcept L c3 N c z₃ ∧ z₁ ∉ availNExcept L c3 N c z₄ := fun hz2Ru => by
    constructor
    · intro hz1R3
      have hz3R1 : z₃ ∈ availNExcept L c3 N c z₁ :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (mem_inter.mp (mem_filter.mp hz1R3).1).1,
          (hVN.matchAt c).inFc _ he33 (mem_insert_self _ _)⟩, fun c' hc' hmem =>
            (mem_filter.mp hz1R3).2 c' hc' (by rw [pair_comm]; exact hmem)⟩
      have hm := hRz_sub hz2Ru (by rw [pair_comm]; exact he12) z₃ hz3R1 (mem_erase.mp hz3De).1 h23.symm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h' | h' | h'
      · exact h13 h'.symm
      · exact h23 h'.symm
      · exact hw3D (h' ▸ (mem_erase.mp hz3De).2)
      · exact hw4D (h' ▸ (mem_erase.mp hz3De).2)
    · intro hz1R4
      have hz4R1 : z₄ ∈ availNExcept L c3 N c z₁ :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (mem_inter.mp (mem_filter.mp hz1R4).1).1,
          (hVN.matchAt c).inFc _ he44 (mem_insert_self _ _)⟩, fun c' hc' hmem =>
            (mem_filter.mp hz1R4).2 c' hc' (by rw [pair_comm]; exact hmem)⟩
      have hm := hRz_sub hz2Ru (by rw [pair_comm]; exact he12) z₄ hz4R1 (mem_erase.mp hz4De).1 h24.symm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with h' | h' | h' | h'
      · exact h14 h'.symm
      · exact h24 h'.symm
      · exact hw3D (h' ▸ (mem_erase.mp hz4De).2)
      · exact hw4D (h' ▸ (mem_erase.mp hz4De).2)
  -- Helper: get degree lower bound for z₃, z₄, z₁, z₂
  have hge_z : ∀ z ∈ D.erase u, (if z ∈ b₁ ∧ z ≠ s then 3 else 4) ≤ (availNExcept L c3 N c z).card := fun z hz =>
    card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
      hVN hcC6 hct1 (mem_erase.mp hz).2 (by rw [if_pos (hDz z hz).1]; have := (hDz z hz).2; omega)
  have hRu_ge := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
    hVN hcC6 hct1 huD (by rw [if_neg hu_unm]; omega)
  have hRu_ge3 : 3 ≤ (availNExcept L c3 N c u).card := by split_ifs at hRu_ge <;> omega
  -- If BOTH z₁ ∈ availNExcept u and z₂ ∈ availNExcept u: at least one of w₃, w₄ is in availNExcept u,
  -- say w₃: then availNExcept z₃ ⊆ {w₃, w₄} (card ≤ 2), contradicting |availNExcept z₃| ≥ 3!
  have hnot_both12 : ¬ (z₁ ∈ availNExcept L c3 N c u ∧ z₂ ∈ availNExcept L c3 N c u) := by
    rintro ⟨hz1, hz2⟩
    have hw_ex : w₃ ∈ availNExcept L c3 N c u ∨ w₄ ∈ availNExcept L c3 N c u := by
      by_contra hneither
      push Not at hneither
      have hsub : availNExcept L c3 N c u ⊆ {z₁, z₂} := fun x hx => by
        have hm := hRu_sub hx
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hneither.1 (h ▸ hx)).elim
        · exact (hneither.2 (h ▸ hx)).elim
      have hc := (card_le_card hsub).trans card_le_two
      omega
    rcases hw_ex with hw3 | hw4
    · have hsub3 : availNExcept L c3 N c z₃ ⊆ {w₃, w₄} := fun y hy => by
        by_cases hyw : y = w₃
        · rw [hyw]; simp
        · have hyu : y ≠ u := fun h => hu_not_z3 (h ▸ hy)
          have hm := hRz_sub hw3 (by rw [pair_comm]; exact he33) y hy hyu hyw
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · exact ((h2_blocks_1 hz2).1 hy).elim
          · exact ((h1_blocks_2 hz1).1 hy).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hc := (card_le_card hsub3).trans card_le_two
      have hg := hge_z z₃ hz3De; split_ifs at hg <;> omega
    · have hsub4 : availNExcept L c3 N c z₄ ⊆ {w₃, w₄} := fun y hy => by
        by_cases hyw : y = w₄
        · rw [hyw]; simp
        · have hyu : y ≠ u := fun h => hu_not_z4 (h ▸ hy)
          have hm := hRz_sub hw4 (by rw [pair_comm]; exact he44) y hy hyu hyw
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · exact ((h2_blocks_1 hz2).2 hy).elim
          · exact ((h1_blocks_2 hz1).2 hy).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hc := (card_le_card hsub4).trans card_le_two
      have hg := hge_z z₄ hz4De; split_ifs at hg <;> omega
  -- Therefore |availNExcept u| = 3, BOTH w₃, w₄ ∈ availNExcept u, and EXACTLY one of z₁, z₂ ∈ availNExcept u!
  have hcases : (z₁ ∈ availNExcept L c3 N c u ∧ z₂ ∉ availNExcept L c3 N c u ∧
      w₃ ∈ availNExcept L c3 N c u ∧ w₄ ∈ availNExcept L c3 N c u) ∨
      (z₂ ∈ availNExcept L c3 N c u ∧ z₁ ∉ availNExcept L c3 N c u ∧
      w₃ ∈ availNExcept L c3 N c u ∧ w₄ ∈ availNExcept L c3 N c u) := by
    by_cases h1 : z₁ ∈ availNExcept L c3 N c u
    · have h2 : z₂ ∉ availNExcept L c3 N c u := fun h2 => hnot_both12 ⟨h1, h2⟩
      have hsub : availNExcept L c3 N c u ⊆ {z₁, w₃, w₄} := fun x hx => by
        have hm := hRu_sub hx; simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (h2 hx).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hw3 : w₃ ∈ availNExcept L c3 N c u := by
        by_contra hnot
        have hsub2 : availNExcept L c3 N c u ⊆ {z₁, w₄} := fun x hx => by
          have hm := hsub hx; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact (hnot hx).elim; exact Or.inr rfl
        have := (card_le_card hsub2).trans card_le_two; omega
      have hw4 : w₄ ∈ availNExcept L c3 N c u := by
        by_contra hnot
        have hsub2 : availNExcept L c3 N c u ⊆ {z₁, w₃} := fun x hx => by
          have hm := hsub hx; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hnot hx).elim
        have := (card_le_card hsub2).trans card_le_two; omega
      exact Or.inl ⟨h1, h2, hw3, hw4⟩
    · have h2 : z₂ ∈ availNExcept L c3 N c u := by
        by_contra h2
        have hsub2 : availNExcept L c3 N c u ⊆ {w₃, w₄} := fun x hx => by
          have hm := hRu_sub hx; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · exact (h1 hx).elim
          · exact (h2 hx).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        have := (card_le_card hsub2).trans card_le_two; omega
      have hsub : availNExcept L c3 N c u ⊆ {z₂, w₃, w₄} := fun x hx => by
        have hm := hRu_sub hx; simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · exact (h1 hx).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hw3 : w₃ ∈ availNExcept L c3 N c u := by
        by_contra hnot
        have hsub2 : availNExcept L c3 N c u ⊆ {z₂, w₄} := fun x hx => by
          have hm := hsub hx; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact (hnot hx).elim; exact Or.inr rfl
        have := (card_le_card hsub2).trans card_le_two; omega
      have hw4 : w₄ ∈ availNExcept L c3 N c u := by
        by_contra hnot
        have hsub2 : availNExcept L c3 N c u ⊆ {z₂, w₃} := fun x hx => by
          have hm := hsub hx; simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (hnot hx).elim
        have := (card_le_card hsub2).trans card_le_two; omega
      exact Or.inr ⟨h2, h1, hw3, hw4⟩
  -- Both branches are symmetric in (z₁, z₂)! Write a single killer for the ordered pair (za, zb)!
  have hkill : ∀ za zb : Fin 13, za ∈ D.erase u → zb ∈ D.erase u → za ≠ zb →
      ({za, zb} : Finset (Fin 13)) ∈ N c →
      za ∈ availNExcept L c3 N c u → zb ∉ availNExcept L c3 N c u →
      w₃ ∈ availNExcept L c3 N c u → w₄ ∈ availNExcept L c3 N c u →
      (zb ∉ availNExcept L c3 N c z₃ ∧ zb ∉ availNExcept L c3 N c z₄) →
      ({za, zb} : Finset (Fin 13)) = {z₁, z₂} → False := by
    intro za zb hzaDe hzbDe hab hea hzaRu hzb_not hw3Ru hw4Ru hzb_blk hpair12
    have hRu_le3 : (availNExcept L c3 N c u).card ≤ 3 := by
      have hsub : availNExcept L c3 N c u ⊆ {za, w₃, w₄} := fun x hx => by
        have hm := hRu_sub hx
        have h12mem : ∀ t, t ∈ ({z₁, z₂} : Finset (Fin 13)) ↔ t = za ∨ t = zb := fun t => by
          rw [← hpair12]; simp
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl
        · rcases (h12mem x).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hzb_not hx).elim
        · rcases (h12mem x).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hzb_not hx).elim
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      exact (card_le_card hsub).trans card_le_three
    have hu_b1ns : u ∈ b₁ ∧ u ≠ s := by by_contra h; rw [if_neg h] at hRu_ge; omega
    have hz3_le3 : (availNExcept L c3 N c z₃).card ≤ 3 := by
      have hsub : availNExcept L c3 N c z₃ ⊆ {za, w₃, w₄} := fun y hy => by
        by_cases hyw : y = w₃
        · rw [hyw]; simp
        · have hyu : y ≠ u := fun h => hu_not_z3 (h ▸ hy)
          have hm := hRz_sub hw3Ru (by rw [pair_comm]; exact he33) y hy hyu hyw
          have h12mem : ∀ t, t ∈ ({z₁, z₂} : Finset (Fin 13)) ↔ t = za ∨ t = zb := fun t => by
            rw [← hpair12]; simp
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · rcases (h12mem y).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hzb_blk.1 hy).elim
          · rcases (h12mem y).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hzb_blk.1 hy).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      exact (card_le_card hsub).trans card_le_three
    have hz4_le3 : (availNExcept L c3 N c z₄).card ≤ 3 := by
      have hsub : availNExcept L c3 N c z₄ ⊆ {za, w₃, w₄} := fun y hy => by
        by_cases hyw : y = w₄
        · rw [hyw]; simp
        · have hyu : y ≠ u := fun h => hu_not_z4 (h ▸ hy)
          have hm := hRz_sub hw4Ru (by rw [pair_comm]; exact he44) y hy hyu hyw
          have h12mem : ∀ t, t ∈ ({z₁, z₂} : Finset (Fin 13)) ↔ t = za ∨ t = zb := fun t => by
            rw [← hpair12]; simp
          simp only [mem_insert, mem_singleton] at hm ⊢
          rcases hm with rfl | rfl | rfl | rfl
          · rcases (h12mem y).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hzb_blk.2 hy).elim
          · rcases (h12mem y).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hzb_blk.2 hy).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      exact (card_le_card hsub).trans card_le_three
    have hz3_b1ns : z₃ ∈ b₁ ∧ z₃ ≠ s := by have := hge_z z₃ hz3De; by_contra h; rw [if_neg h] at this; omega
    have hz4_b1ns : z₄ ∈ b₁ ∧ z₄ ≠ s := by have := hge_z z₄ hz4De; by_contra h; rw [if_neg h] at this; omega
    -- Now s ∈ b₁ ∩ D must be za or zb (since u, z₃, z₄ ≠ s)!
    have hs_mem := hs_inD ⟨u, mem_inter.mpr ⟨hu_b1ns.1, huD⟩⟩
    have hs_b1 : s ∈ b₁ := (mem_inter.mp hs_mem).1
    have hs_De : s ∈ D.erase u := mem_erase.mpr ⟨hu_b1ns.2.symm, (mem_inter.mp hs_mem).2⟩
    have hs_12 : s = za ∨ s = zb := by
      rw [hDe_eq] at hs_De
      simp only [mem_insert, mem_singleton] at hs_De
      have h12mem : ∀ t, t ∈ ({z₁, z₂} : Finset (Fin 13)) ↔ t = za ∨ t = zb := fun t => by
        rw [← hpair12]; simp
      rcases hs_De with rfl | rfl | rfl | rfl
      · exact (h12mem s).mp (by simp)
      · exact (h12mem s).mp (by simp)
      · exact (hz3_b1ns.2 rfl).elim
      · exact (hz4_b1ns.2 rfl).elim
    rcases hs_12 with rfl | rfl
    · -- s = za ∈ availNExcept u, impossible since s, u ∈ b₁!
      exact ((mem_N2_iff_no_L3 L hsize hlin hcov).mp
        (mem_inter.mp (mem_filter.mp hzaRu).1).1).2 b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩)
          ⟨hu_b1ns.1, hs_b1⟩
    · -- s = zb: availNExcept s ⊆ {za, w₃, w₄} (u ∉ availNExcept s since s, u ∈ b₁!), card ≤ 3 < 4!
      have hRs_le3 : (availNExcept L c3 N c s).card ≤ 3 := by
        have hsub : availNExcept L c3 N c s ⊆ {za, w₃, w₄} := fun y hy => by
          by_cases hyza : y = za
          · rw [hyza]; simp
          · have hyu : y ≠ u := fun h =>
              ((mem_N2_iff_no_L3 L hsize hlin hcov).mp (mem_inter.mp (mem_filter.mp hy).1).1).2
                b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩) ⟨hs_b1, h ▸ hu_b1ns.1⟩
            have hm := hRz_sub hzaRu hea y hy hyu hyza
            have h12mem : ∀ t, t ∈ ({z₁, z₂} : Finset (Fin 13)) ↔ t = za ∨ t = s := fun t => by
              rw [← hpair12]; simp
            have hys : y ≠ s := mem_N2_ne L (mem_inter.mp (mem_filter.mp hy).1).1
            simp only [mem_insert, mem_singleton] at hm ⊢
            rcases hm with rfl | rfl | rfl | rfl
            · rcases (h12mem y).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hys rfl).elim
            · rcases (h12mem y).mp (by simp) with rfl | rfl; exact Or.inl rfl; exact (hys rfl).elim
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        exact (card_le_card hsub).trans card_le_three
      have hRs_ge4 := hge_z s hzbDe
      rw [if_neg (fun h => h.2 rfl)] at hRs_ge4
      omega
  rcases hcases with ⟨h1, h2, hw3, hw4⟩ | ⟨h2, h1, hw3, hw4⟩
  · exact hkill z₁ z₂ hz1De hz2De h12 he12 h1 h2 hw3 hw4 (h1_blocks_2 h1) rfl
  · exact hkill z₂ z₁ hz2De hz1De h12.symm (by rw [pair_comm]; exact he12) h2 h1 hw3 hw4
      (h2_blocks_1 h2) (pair_comm z₂ z₁)

/-- Helper for `extend_two_big_10` when `|D| = 5`, `D ⊆ Fc c`, `M_in = ∅` (all 4 edges of `N c`
leave `D \ {u}` to `W` of size 4, leaving 1 unmatched `y₀ ∈ Fc c \ (D ∪ W)`), and `b₁ ∩ D ≠ ∅`. -/
lemma big10_no_r0_b1_nonempty (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 C6 N)
    {c : Fin 7} (hcC6 : c ∈ C6) (hct1 : (triplesOf L c3 c).card = 1)
    (hopt_c : ∀ N', ValidOn L c3 C6 N' → (∀ c' ∈ C6, c' ≠ c → N' c' = N c') →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N' ≤
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N)
    {u : Fin 13} (huD : u ∈ Dset L)
    (hu_lt : degN N u < 2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0))
    (huFc : u ∈ Fc L c3 c) (hu_unm : ¬ matchedIn (N c) u)
    (hD5 : (Dset L).card = 5) (hDFc : Dset L ⊆ Fc L c3 c)
    (hDz : ∀ z ∈ (Dset L).erase u, matchedIn (N c) z ∧
      degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0))
    (hMout : ∀ e ∈ N c, ∃ z ∈ (Dset L).erase u, ∃ w ∉ Dset L, e = {z, w})
    (hb1ne : (b₁ ∩ Dset L).Nonempty) :
    False := by
  let D := Dset L
  let need : Fin 13 → ℕ := fun v =>
    if v ∈ D then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0
  have hd3_2 := all_d3_eq_two_of_card_D5 L b₁ hL3 hb₁L hb₁4 hb3 hdeg hD5
  have hFc10 : (Fc L c3 c).card = 10 := by
    have := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 hcC6; omega
  have hu_lt' : degN N u < need u := by
    change degN N u < if u ∈ D then _ else 0; rw [if_pos huD]; exact hu_lt
  let W := (Fc L c3 c \ D).filter (matchedIn (N c))
  have hW_mem : ∀ w, w ∈ W ↔ ∃ z ∈ D.erase u, ({w, z} : Finset (Fin 13)) ∈ N c := by
    intro w
    constructor
    · intro hw
      have hwNotD := (mem_sdiff.mp (mem_filter.mp hw).1).2
      obtain ⟨e, heNc, hwe⟩ := (mem_filter.mp hw).2
      obtain ⟨z, hzDe, w', hw'D, rfl⟩ := hMout e heNc
      simp only [mem_insert, mem_singleton] at hwe
      have hww' : w = w' := hwe.resolve_left (fun h => hwNotD (h ▸ (mem_erase.mp hzDe).2))
      rw [hww']
      exact ⟨z, hzDe, by rw [pair_comm]; exact heNc⟩
    · rintro ⟨z, _, hwz⟩
      have hwFc : w ∈ Fc L c3 c := (hVN.matchAt c).inFc _ hwz (mem_insert_self _ _)
      obtain ⟨z', hz'De, w', hw'D, heq⟩ := hMout {w, z} hwz
      have hne_wz : w ≠ z := by
        intro h; subst h; have hc := (mem_filter.mp ((hVN.matchAt c).sub hwz)).2; simp at hc
      have hmw : w ∈ ({z', w'} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hmw
      have hwNotD : w ∉ D := by
        rcases hmw with rfl | rfl
        · have hmz : z ∈ ({w, w'} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hmz
          have hzw' := hmz.resolve_left hne_wz.symm
          -- Wait: z ∈ D.erase u so z ∈ D, contradicting hw'D!
          exact (hw'D (hzw' ▸ (mem_erase.mp (by assumption : z ∈ D.erase u)).2)).elim
        · exact hw'D
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwFc, hwNotD⟩, ⟨{w, z}, hwz, mem_insert_self _ _⟩⟩
  have hW4 : W.card = 4 := by
    have hex : ∀ z ∈ D.erase u, ∃ w ∈ W, ({z, w} : Finset (Fin 13)) ∈ N c := fun z hz => by
      obtain ⟨w, _, hzw⟩ := partner_of_matched (hVN.matchAt c) (hDz z hz).1
      exact ⟨w, (hW_mem w).mpr ⟨z, hz, by rw [pair_comm]; exact hzw⟩, hzw⟩
    choose! p hp using hex
    have hbij : (D.erase u).card = W.card := by
      refine card_bij (fun z _ => p z) (fun z hz => (hp z hz).1) ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ heq
        exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hp z₁ hz₁).2)
          (by rw [pair_comm, heq]; exact (hp z₂ hz₂).2)
      · intro w hw
        obtain ⟨z, hzDe, hwz⟩ := (hW_mem w).mp hw
        refine ⟨z, hzDe, ?_⟩
        exact partner_unique (hVN.matchAt c) (hp z hzDe).2 (by rw [pair_comm]; exact hwz)
    rw [card_erase_of_mem huD, hD5] at hbij; omega
  have hW_sub : W ⊆ Fc L c3 c \ D := filter_subset _ _
  have hU_card : ((Fc L c3 c \ D) \ W).card = 1 := by
    rw [card_sdiff_of_subset hW_sub, card_sdiff_of_subset hDFc, hFc10, hD5, hW4]
  obtain ⟨y₀, hy₀_eq⟩ := card_eq_one.mp hU_card
  have hy₀_mem : y₀ ∈ (Fc L c3 c \ D) \ W := by rw [hy₀_eq]; exact mem_singleton_self y₀
  have hy₀Fc : y₀ ∈ Fc L c3 c := (mem_sdiff.mp (mem_sdiff.mp hy₀_mem).1).1
  have hy₀D : y₀ ∉ D := (mem_sdiff.mp (mem_sdiff.mp hy₀_mem).1).2
  have hy₀W : y₀ ∉ W := (mem_sdiff.mp hy₀_mem).2
  have hRu_eq : availNExcept L c3 N c u = availN L c3 N c u := by
    ext w; simp only [availNExcept, availN, mem_filter]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun c' hc' => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun c' _ => h2 c'⟩⟩
    by_cases hcc : c' = c
    · rw [hcc] at hc'; exact hu_unm ⟨{u, w}, hc', mem_insert_self _ _⟩
    · exact h2 c' hcc hc'
  have hRu_subW : availNExcept L c3 N c u ⊆ W := by
    intro w hw
    rw [hRu_eq] at hw
    obtain ⟨z, hzu, _, hwz, hzcrit⟩ := op12_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
      (mem_inter.mp (mem_filter.mp hw).1).1 (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
    exact (hW_mem w).mpr ⟨z, mem_erase.mpr ⟨hzu, hzcrit.1⟩, hwz⟩
  let S₀ := insert u ((D.erase u).filter fun z => ∃ w ∈ availNExcept L c3 N c u, ({w, z} : Finset (Fin 13)) ∈ N c)
  have hS₀_subD : S₀ ⊆ D := insert_subset huD ((filter_subset _ _).trans (erase_subset _ _))
  -- Every v ∈ S₀ has availNExcept v ⊆ W!
  have hS₀_W : ∀ v ∈ S₀, availNExcept L c3 N c v ⊆ W := by
    intro v hv y hy
    rcases mem_insert.mp hv with rfl | hv'
    · exact hRu_subW hy
    · obtain ⟨w, hwRu, hwv⟩ := (mem_filter.mp hv').2
      by_cases hyw : y = w
      · exact hyw ▸ hRu_subW hwRu
      · by_cases hyu : y = u
        · exfalso
          -- y = u ∈ availNExcept v means v ∈ availNExcept u ⊆ W, contradicting v ∈ D!
          have hvRu : v ∈ availNExcept L c3 N c u :=
            mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (hyu ▸ (mem_inter.mp (mem_filter.mp hy).1).1),
              hDFc (mem_erase.mp (mem_filter.mp hv').1).2⟩, fun c' hc' hmem =>
                (mem_filter.mp hy).2 c' hc' (by rw [pair_comm, hyu]; exact hmem)⟩
          exact (mem_sdiff.mp (hW_sub (hRu_subW hvRu))).2 (mem_erase.mp (mem_filter.mp hv').1).2
        · have hw_free : ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c' := by
            rw [hRu_eq] at hwRu; exact (mem_filter.mp hwRu).2
          have hvy_free : ∀ c' : Fin 7, ({v, y} : Finset (Fin 13)) ∉ N c' := fun c' hc' => by
            by_cases hcc : c' = c
            · rw [hcc] at hc'
              exact hyw (partner_unique (hVN.matchAt c) hc' (by rw [pair_comm]; exact hwv))
            · exact (mem_filter.mp hy).2 c' hcc hc'
          obtain ⟨q, hqu, _, _, _, hyq, hqcrit⟩ := op34_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
            (mem_inter.mp (mem_filter.mp hwRu).1).1 (mem_inter.mp (mem_filter.mp hwRu).1).2 hw_free hwv
            (mem_inter.mp (mem_filter.mp hy).1).1 (mem_inter.mp (mem_filter.mp hy).1).2 hyu hyw hvy_free
          exact (hW_mem y).mpr ⟨q, mem_erase.mpr ⟨hqu, hqcrit.1⟩, hyq⟩
  -- |S₀| ≥ 4!
  have hS₀_ge4 : 4 ≤ S₀.card := by
    have hRu_ge := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
      hVN hcC6 hct1 huD (by rw [if_neg hu_unm]; omega)
    have hRu_ge3 : 3 ≤ (availNExcept L c3 N c u).card := by split_ifs at hRu_ge <;> omega
    have hfil_ge : (availNExcept L c3 N c u).card ≤
        ((D.erase u).filter fun z => ∃ w ∈ availNExcept L c3 N c u, ({w, z} : Finset (Fin 13)) ∈ N c).card := by
      have hex : ∀ w ∈ availNExcept L c3 N c u,
          ∃ z ∈ (D.erase u).filter (fun z => ∃ w' ∈ availNExcept L c3 N c u, ({w', z} : Finset (Fin 13)) ∈ N c),
            ({w, z} : Finset (Fin 13)) ∈ N c := fun w hw => by
        obtain ⟨z, hzDe, hwz⟩ := (hW_mem w).mp (hRu_subW hw)
        exact ⟨z, mem_filter.mpr ⟨hzDe, ⟨w, hw, hwz⟩⟩, hwz⟩
      choose! f hf using hex
      refine card_le_card_of_injOn f (fun w hw => (hf w hw).1) ?_
      intro w₁ hw₁ w₂ hw₂ heq
      exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hf w₁ hw₁).2)
        (by rw [pair_comm, heq]; exact (hf w₂ hw₂).2)
    have hu_not : u ∉ (D.erase u).filter fun z => ∃ w ∈ availNExcept L c3 N c u, ({w, z} : Finset (Fin 13)) ∈ N c :=
      fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    rw [card_insert_of_notMem hu_not]; omega
  -- Helper: any v ∈ D \ b₁ has a unique triple T_s containing s ∈ b₁? Better: any v ∈ D \ b₁ lying on a
  -- triple T with s ∈ T (s ∈ b₁) has at least 2 N2-neighbors in b₁.erase s, hence at least 1 availNExcept-neighbor in b₁.erase s!
  have hs_mem := hs_inD hb1ne
  have hs_b1 : s ∈ b₁ := (mem_inter.mp hs_mem).1
  have hs_D : s ∈ D := (mem_inter.mp hs_mem).2
  have hs_deg_ex : degN N s - (if matchedIn (N c) s then 1 else 0) = 0 := by
    have hs2 := hd3_2 s hs_D
    by_cases hsu : s = u
    · subst hsu; rw [if_neg hu_unm]; rw [if_pos ⟨rfl, hs_b1⟩] at hu_lt; dsimp [defV] at hu_lt; omega
    · have h1 := hDz s (mem_erase.mpr ⟨hsu, hs_D⟩)
      rw [if_pos h1.1]; rw [if_pos ⟨rfl, hs_b1⟩] at h1; dsimp [defV] at h1; omega
  -- Therefore EVERY N2-neighbor of s in Fc c is in availNExcept s!
  have hs_avail_eq : ∀ w ∈ Fc L c3 c, w ∈ N2 L s → w ∈ availNExcept L c3 N c s := fun w hwFc hwN2 => by
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨hwN2, hwFc⟩, fun c' hc' hmem => ?_⟩
    have hcm : c' ∈ (univ.filter fun x : Fin 7 => matchedIn (N x) s).erase c :=
      mem_erase.mpr ⟨hc', mem_filter.mpr ⟨mem_univ _, ⟨{s, w}, hmem, mem_insert_self _ _⟩⟩⟩
    have hpos : 0 < ((univ.filter fun x : Fin 7 => matchedIn (N x) s).erase c).card := card_pos.mpr ⟨c', hcm⟩
    have her : ((univ.filter fun x : Fin 7 => matchedIn (N x) s).erase c).card +
        (if matchedIn (N c) s then 1 else 0) = degN N s := by
      by_cases hm : matchedIn (N c) s
      · have h1 : c ∈ univ.filter fun x : Fin 7 => matchedIn (N x) s := mem_filter.mpr ⟨mem_univ _, hm⟩
        rw [if_pos hm, card_erase_of_mem h1]; have := card_pos.mpr ⟨c, h1⟩; dsimp only [degN]; omega
      · have hnot : c ∉ univ.filter fun x : Fin 7 => matchedIn (N x) s := fun h => hm (mem_filter.mp h).2
        rw [if_neg hm, erase_eq_of_notMem hnot]; dsimp only [degN]; omega
    omega
  -- Key killer lemma: if b₁ ⊆ insert y₀ D, then ANY v ∈ D \ b₁ has ≥ 1 availNExcept-neighbor in b₁.erase s!
  -- Wait: even better! If v ∈ D \ b₁ AND v ∉ N2 s (so v shares a triple T_s with s ∈ b₁), then
  -- v has ≥ 2 N2-neighbors in b₁.erase s, so if b₁.erase s ⊆ Fc c, v has ≥ 1 availNExcept-neighbor in b₁.erase s!
  have hkill_b1_sub : b₁ ⊆ insert y₀ D → False := by
    intro hb1_sub
    -- First, |D \ b₁| ≥ 1 (since |D| = 5, |b₁| = 4). In fact pick any v ∈ D \ b₁:
    -- v has d3 v = 2, and by card_b1_inter_N2_ge, (b₁ ∩ N2 v).card ≥ 4 - 2 = 2!
    -- Wait: if s ∉ N2 v, then b₁ ∩ N2 v ⊆ b₁.erase s! Even better: we don't even need s ∉ N2 v!
    -- Just ANY v ∈ D \ b₁ has (b₁ ∩ N2 v).card ≥ 2!!
    -- Since b₁ ⊆ insert y₀ D ⊆ Fc c, b₁ ∩ N2 v ⊆ N2 v ∩ Fc c!
    -- And deg_{N \ {c}}(v) ≤ 1! So at least 2 - 1 = 1 vertex x ∈ b₁ lies in availNExcept v!!
    have hv_ex_x : ∀ v ∈ D \ b₁, ∃ x ∈ b₁, x ∈ availNExcept L c3 N c v := fun v hv => by
      have hvD := (mem_sdiff.mp hv).1
      have hvb1 := (mem_sdiff.mp hv).2
      have h2 := card_b1_inter_N2_ge L b₁ hsize hlin hcov hb₁L hb₁4 hvb1
      have hv2 := hd3_2 v hvD
      have hdeg_ex : degN N v - (if matchedIn (N c) v then 1 else 0) ≤ 1 := by
        by_cases hvu : v = u
        · subst hvu; rw [if_neg hu_unm]; rw [if_neg (fun h => hvb1 h.2)] at hu_lt; dsimp [defV] at hu_lt; omega
        · have h1 := hDz v (mem_erase.mpr ⟨hvu, hvD⟩)
          rw [if_pos h1.1]; rw [if_neg (fun h => hvb1 h.2)] at h1; dsimp [defV] at h1; omega
      have hused_le : ((b₁ ∩ N2 L v).filter fun x =>
          ¬ ∀ c' : Fin 7, c' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c').card ≤ 1 := by
        have hex : ∀ x ∈ (b₁ ∩ N2 L v).filter (fun x =>
            ¬ ∀ c' : Fin 7, c' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c'),
            ∃ c' : Fin 7, c' ≠ c ∧ ({v, x} : Finset (Fin 13)) ∈ N c' := fun x hx => by
          have h := (mem_filter.mp hx).2; push Not at h; exact h
        choose! f hf using hex
        have hinj : ((b₁ ∩ N2 L v).filter fun x =>
            ¬ ∀ c' : Fin 7, c' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c').card ≤
            ((univ.filter fun c' : Fin 7 => matchedIn (N c') v).erase c).card := by
          refine card_le_card_of_injOn f (fun x hx => mem_erase.mpr
            ⟨(hf x hx).1, mem_filter.mpr ⟨mem_univ _, ⟨{v, x}, (hf x hx).2, mem_insert_self _ _⟩⟩⟩) ?_
          intro x₁ hx₁ x₂ hx₂ heq
          exact partner_unique (hVN.matchAt (f x₁)) (hf x₁ hx₁).2 (heq ▸ (hf x₂ hx₂).2)
        have her : ((univ.filter fun c' : Fin 7 => matchedIn (N c') v).erase c).card +
            (if matchedIn (N c) v then 1 else 0) = degN N v := by
          by_cases hm : matchedIn (N c) v
          · have h1 : c ∈ univ.filter fun c' : Fin 7 => matchedIn (N c') v := mem_filter.mpr ⟨mem_univ _, hm⟩
            rw [if_pos hm, card_erase_of_mem h1]; have := card_pos.mpr ⟨c, h1⟩; dsimp only [degN]; omega
          · have hnot : c ∉ univ.filter fun c' : Fin 7 => matchedIn (N c') v := fun h => hm (mem_filter.mp h).2
            rw [if_neg hm, erase_eq_of_notMem hnot]; dsimp only [degN]; omega
        omega
      have hpart := card_filter_add_card_filter_not (s := b₁ ∩ N2 L v)
        (fun x => ∀ c' : Fin 7, c' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c')
      have hpos : 0 < ((b₁ ∩ N2 L v).filter fun x =>
          ∀ c' : Fin 7, c' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c').card := by omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      have hxb1 := (mem_inter.mp (mem_filter.mp hx).1).1
      have hxN2 := (mem_inter.mp (mem_filter.mp hx).1).2
      have hxFc : x ∈ Fc L c3 c := by
        rcases mem_insert.mp (hb1_sub hxb1) with rfl | hxD
        · exact hy₀Fc
        · exact hDFc hxD
      exact ⟨x, hxb1, mem_filter.mpr ⟨mem_inter.mpr ⟨hxN2, hxFc⟩, (mem_filter.mp hx).2⟩⟩
    -- Note: for any v ∈ S₀ and x ∈ b₁, x ∉ W (since b₁ ⊆ insert y₀ D and W is disjoint from insert y₀ D!),
    -- so x ∉ availNExcept v!
    have hb1_notW : ∀ x ∈ b₁, x ∉ W := fun x hx hxW => by
      rcases mem_insert.mp (hb1_sub hx) with rfl | hxD
      · exact hy₀W hxW
      · exact (mem_sdiff.mp (hW_sub hxW)).2 hxD
    -- If SOME v ∈ (D \ b₁) ∩ S₀ exists: immediate contradiction via hv_ex_x!
    by_cases hexS₀ : ((D \ b₁) ∩ S₀).Nonempty
    · obtain ⟨v, hv⟩ := hexS₀
      obtain ⟨x, hxb1, hxAv⟩ := hv_ex_x v (mem_inter.mp hv).1
      exact hb1_notW x hxb1 (hS₀_W v (mem_inter.mp hv).2 hxAv)
    · -- Otherwise (D \ b₁) ∩ S₀ = ∅, so S₀ ⊆ b₁ ∩ D!
      -- Since |S₀| ≥ 4 and |b₁| = 4, S₀ = b₁ ⊆ D, and |D \ b₁| = 1 (say {v*}).
      -- Pick x ∈ b₁ (= S₀!) from hv_ex_x v*: then v* ∈ availNExcept x, contradicting v* ∈ D (so v* ∉ W)!
      have hS₀_sub_b1 : S₀ ⊆ b₁ := fun x hx => by
        by_contra hnot
        exact hexS₀ ⟨x, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hS₀_subD hx, hnot⟩, hx⟩⟩
      have hS₀_eq_b1 : S₀ = b₁ := eq_of_subset_of_card_le hS₀_sub_b1 (by omega)
      have hDb1_pos : 0 < (D \ b₁).card := by
        have h1 : (D ∩ b₁).card ≤ 4 := (card_le_card inter_subset_right).trans (by omega)
        have h2 := card_sdiff_add_card_inter D b₁
        change D.card = 5 at hD5
        omega
      obtain ⟨v, hv⟩ := card_pos.mp hDb1_pos
      obtain ⟨x, hxb1, hxAv⟩ := hv_ex_x v hv
      have hvAvx : v ∈ availNExcept L c3 N c x :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (mem_inter.mp (mem_filter.mp hxAv).1).1,
          hDFc (mem_sdiff.mp hv).1⟩, fun c' hc' hmem =>
            (mem_filter.mp hxAv).2 c' hc' (by rw [pair_comm]; exact hmem)⟩
      exact (mem_sdiff.mp (hW_sub (hS₀_W x (hS₀_eq_b1.symm ▸ hxb1) hvAvx))).2 (mem_sdiff.mp hv).1
  -- Now prove b₁ ⊆ insert y₀ D!
  by_cases hsS₀ : s ∈ S₀
  · -- s ∈ S₀ has availNExcept s ⊆ W, so (insert y₀ D).erase s (card 5) is disjoint from N2 s!
    -- Since s ∈ b₁ has d3 s = 2, |univ.erase s \ N2 s| = 5, so univ.erase s \ N2 s = (insert y₀ D).erase s,
    -- hence b₁.erase s ⊆ (insert y₀ D).erase s, so b₁ ⊆ insert y₀ D!
    apply hkill_b1_sub
    have hdisj : (insert y₀ D).erase s ⊆ univ.erase s \ N2 L s := fun x hx => by
      have hxs := (mem_erase.mp hx).1
      have hxI := (mem_erase.mp hx).2
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxs, mem_univ _⟩, fun hxN2 => ?_⟩
      have hxFc : x ∈ Fc L c3 c := by
        rcases mem_insert.mp hxI with rfl | hxD; exact hy₀Fc; exact hDFc hxD
      have hxW := hS₀_W s hsS₀ (hs_avail_eq x hxFc hxN2)
      rcases mem_insert.mp hxI with rfl | hxD
      · exact hy₀W hxW
      · exact (mem_sdiff.mp (hW_sub hxW)).2 hxD
    have hcard_I : ((insert y₀ D).erase s).card = 5 := by
      rw [card_erase_of_mem (mem_insert_of_mem hs_D), card_insert_of_notMem hy₀D, hD5]
    have hcard_non : (univ.erase s \ N2 L s).card = 5 := by
      have hsubN : N2 L s ⊆ univ.erase s := fun w hw => mem_erase.mpr ⟨mem_N2_ne L hw, mem_univ _⟩
      have hN2f := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 s
      rw [if_pos hs_b1, hd3_2 s hs_D] at hN2f
      rw [card_sdiff_of_subset hsubN, card_erase_of_mem (mem_univ s), card_univ, Fintype.card_fin]
      omega
    have heq : (insert y₀ D).erase s = univ.erase s \ N2 L s :=
      eq_of_subset_of_card_le hdisj (by omega)
    intro x hxb1
    by_cases hxs : x = s
    · exact hxs ▸ mem_insert_of_mem hs_D
    · have hxn : x ∈ univ.erase s \ N2 L s := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxs, mem_univ _⟩, fun hxN2 =>
        ((mem_N2_iff_no_L3 L hsize hlin hcov).mp hxN2).2 b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩) ⟨hs_b1, hxb1⟩⟩
      rw [← heq] at hxn
      exact (mem_erase.mp hxn).2
  · -- s ∉ S₀: then S₀ = D.erase s, u ∈ b₁ \ {s}, and s's partner w₄ ∈ W satisfies w₄ ∉ availNExcept u!
    have hS₀_eq : S₀ = D.erase s := eq_of_subset_of_card_le
      (fun x hx => mem_erase.mpr ⟨fun h => hsS₀ (h ▸ hx), hS₀_subD hx⟩)
      (by rw [card_erase_of_mem hs_D, hD5]; omega)
    have hus : u ≠ s := fun h => hsS₀ (h ▸ mem_insert_self _ _)
    have hRu_lt4 : (availNExcept L c3 N c u).card < 4 := by
      obtain ⟨w₄, _, hsw₄⟩ := partner_of_matched (hVN.matchAt c) (hDz s (mem_erase.mpr ⟨hus.symm, hs_D⟩)).1
      have hw₄W : w₄ ∈ W := (hW_mem w₄).mpr ⟨s, mem_erase.mpr ⟨hus.symm, hs_D⟩, by rw [pair_comm]; exact hsw₄⟩
      have hw₄_not : w₄ ∉ availNExcept L c3 N c u := fun h =>
        hsS₀ (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hus.symm, hs_D⟩, ⟨w₄, h, by rw [pair_comm]; exact hsw₄⟩⟩))
      have hsub : availNExcept L c3 N c u ⊆ W.erase w₄ := fun x hx =>
        mem_erase.mpr ⟨fun h => hw₄_not (h ▸ hx), hRu_subW hx⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hw₄W, hW4] at hc; omega
    have hu_b1 : u ∈ b₁ := by
      have hRu_ge := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
        hVN hcC6 hct1 huD (by rw [if_neg hu_unm]; omega)
      by_contra hnot; rw [if_neg (fun h => hnot h.1)] at hRu_ge; omega
    -- Look at u ∈ b₁ \ {s}: u has deg_{N \ {c}}(u) ≤ 1 and |univ.erase u \ N2 u| = 5!
    -- Meanwhile, ((insert y₀ D).erase u) (card 5) AND w₄ (∉ insert y₀ D) are ALL 6 outside availNExcept u!
    -- So ALL 6 vertices of insert w₄ ((insert y₀ D).erase u) are outside availNExcept u,
    -- hence EVERY vertex of univ.erase u \ N2 u (including b₁.erase u!) MUST lie in insert w₄ ((insert y₀ D).erase u)!
    obtain ⟨w₄, _, hsw₄⟩ := partner_of_matched (hVN.matchAt c) (hDz s (mem_erase.mpr ⟨hus.symm, hs_D⟩)).1
    have hw₄W : w₄ ∈ W := (hW_mem w₄).mpr ⟨s, mem_erase.mpr ⟨hus.symm, hs_D⟩, by rw [pair_comm]; exact hsw₄⟩
    have hw₄_not : w₄ ∉ availNExcept L c3 N c u := fun h =>
      hsS₀ (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hus.symm, hs_D⟩, ⟨w₄, h, by rw [pair_comm]; exact hsw₄⟩⟩))
    have hw₄_notI : w₄ ∉ insert y₀ D := fun h => by
      rcases mem_insert.mp h with rfl | hD; exact hy₀W hw₄W; exact (mem_sdiff.mp (hW_sub hw₄W)).2 hD
    let Bad := insert w₄ ((insert y₀ D).erase u)
    have hBad6 : Bad.card = 6 := by
      rw [card_insert_of_notMem (fun h => hw₄_notI (mem_erase.mp h).2),
          card_erase_of_mem (mem_insert_of_mem huD), card_insert_of_notMem hy₀D, hD5]
    -- Bad ⊆ (Fc c).erase u \ availNExcept u, and |(Fc c).erase u \ availNExcept u| ≤ 6!
    -- Wait: EVEN SIMPLER! Show b₁ ⊆ insert y₀ D directly by showing EVERY x ∈ b₁.erase u lies in Bad,
    -- AND w₄ ∉ b₁ (since {s, w₄} ∈ N c ⊆ L2 and s ∈ b₁)!
    have hw₄_not_b1 : w₄ ∉ b₁ := fun hb =>
      ((mem_N2_iff_no_L3 L hsize hlin hcov).mp (mem_filter.mpr ⟨mem_univ _, (hVN.matchAt c).sub hsw₄⟩)).2
        b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩) ⟨hs_b1, hb⟩
    -- Count how many vertices of (univ.erase u) are NOT in availNExcept u:
    -- Wait: vertices of Fc c.erase u \ availNExcept u have card 9 - |availNExcept u| ≤ 9 - 3 = 6!
    -- Since Bad ⊆ (Fc c).erase u \ availNExcept u and |Bad| = 6, Bad = (Fc c).erase u \ availNExcept u!
    -- Wait: what if some x ∈ b₁ is NOT in Fc c (i.e., x ∈ T_c)?!
    -- CHECK THAT!! Could b* ∈ b₁ lie in T_c (outside Fc c)?!
    -- WAIT A SECOND!! Let's check: we ALREADY proved s has ZERO N2-edges to D.erase s!
    -- Let's check: does Bad = (Fc c).erase u \ availNExcept u force b* ∈ Fc c?!
    -- Wait: |univ.erase u \ N2 u| = 5, and at most 1 edge of N \ {c} hits u, so
    -- |(univ.erase u) \ (N2 u \ used(u))| ≤ 6!
    -- Wait: Bad ⊆ (univ.erase u) \ (N2 u \ used(u))!
    -- Because EVERY x ∈ Bad is in Fc c, and x ∉ availNExcept u => x ∉ N2 u OR ∃ c' ≠ c, {u, x} ∈ N c'!
    -- YES!! (univ.erase u) \ {x ∈ N2 u | ∀ c' ≠ c, {u, x} ∉ N c'} has card ≤ 5 + 1 = 6!!
    -- AND Bad (card 6) is a SUBSET of that set!! SO THEY ARE EQUAL, HENCE b₁.erase u ⊆ Bad!!
    let FreeU := (N2 L u).filter fun x => ∀ c' : Fin 7, c' ≠ c → ({u, x} : Finset (Fin 13)) ∉ N c'
    have hBad_sub : Bad ⊆ univ.erase u \ FreeU := fun x hx => by
      have hxFc : x ∈ Fc L c3 c := by
        rcases mem_insert.mp hx with rfl | hx'
        · exact (mem_sdiff.mp (hW_sub hw₄W)).1
        · rcases mem_insert.mp (mem_erase.mp hx').2 with rfl | hxD; exact hy₀Fc; exact hDFc hxD
      have hxu : x ≠ u := by
        rcases mem_insert.mp hx with rfl | hx'
        · exact fun h => hw₄_notI (h ▸ mem_insert_of_mem huD)
        · exact (mem_erase.mp hx').1
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxu, mem_univ _⟩, fun hxF => ?_⟩
      have hxAv : x ∈ availNExcept L c3 N c u :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hxF).1, hxFc⟩, (mem_filter.mp hxF).2⟩
      rcases mem_insert.mp hx with rfl | hx'
      · exact hw₄_not hxAv
      · have hxW := hRu_subW hxAv
        rcases mem_insert.mp (mem_erase.mp hx').2 with rfl | hxD
        · exact hy₀W hxW
        · exact (mem_sdiff.mp (hW_sub hxW)).2 hxD
    have hFreeU_ge : 6 ≤ FreeU.card := by
      have hN2f := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 u
      rw [if_pos hu_b1, hd3_2 u huD] at hN2f
      have hpart := card_filter_add_card_filter_not (s := N2 L u)
        (fun x => ∀ c' : Fin 7, c' ≠ c → ({u, x} : Finset (Fin 13)) ∉ N c')
      have hused_le : ((N2 L u).filter fun x =>
          ¬ ∀ c' : Fin 7, c' ≠ c → ({u, x} : Finset (Fin 13)) ∉ N c').card ≤ 1 := by
        have hex : ∀ x ∈ (N2 L u).filter (fun x =>
            ¬ ∀ c' : Fin 7, c' ≠ c → ({u, x} : Finset (Fin 13)) ∉ N c'),
            ∃ c' : Fin 7, c' ≠ c ∧ ({u, x} : Finset (Fin 13)) ∈ N c' := fun x hx => by
          have h := (mem_filter.mp hx).2; push Not at h; exact h
        choose! f hf using hex
        have hinj : ((N2 L u).filter fun x =>
            ¬ ∀ c' : Fin 7, c' ≠ c → ({u, x} : Finset (Fin 13)) ∉ N c').card ≤ degN N u := by
          refine card_le_card_of_injOn f (fun x hx => mem_filter.mpr
            ⟨mem_univ _, ⟨{u, x}, (hf x hx).2, mem_insert_self _ _⟩⟩) ?_
          intro x₁ hx₁ x₂ hx₂ heq
          exact partner_unique (hVN.matchAt (f x₁)) (hf x₁ hx₁).2 (heq ▸ (hf x₂ hx₂).2)
        have hu2 := hd3_2 u huD
        rw [if_neg (fun h => hus h.1)] at hu_lt; dsimp [defV] at hu_lt; omega
      change FreeU.card + _ = (N2 L u).card at hpart; omega
    have hcard_rhs : (univ.erase u \ FreeU).card ≤ 6 := by
      have hsub : FreeU ⊆ univ.erase u := fun x hx =>
        mem_erase.mpr ⟨mem_N2_ne L (mem_filter.mp hx).1, mem_univ _⟩
      rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
      omega
    have hBad_eq : Bad = univ.erase u \ FreeU := eq_of_subset_of_card_le hBad_sub (by omega)
    apply hkill_b1_sub
    intro x hxb1
    by_cases hxu : x = u
    · exact hxu ▸ mem_insert_of_mem huD
    · have hxmem : x ∈ univ.erase u \ FreeU := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxu, mem_univ _⟩, fun hxF =>
        ((mem_N2_iff_no_L3 L hsize hlin hcov).mp (mem_filter.mp hxF).1).2
          b₁ (mem_filter.mpr ⟨hb₁L, by omega⟩) ⟨hu_b1, hxb1⟩⟩
      rw [← hBad_eq] at hxmem
      rcases mem_insert.mp hxmem with rfl | hx'
      · exact (hw₄_not_b1 hxb1).elim
      · exact (mem_erase.mp hx').2

/- ### Two-color update helpers -/

lemma degN_update2 (N : Fin 7 → Finset (Finset (Fin 13)))
    {c₁ c₂ : Fin 7} (hc12 : c₁ ≠ c₂) (M₁ M₂ : Finset (Finset (Fin 13))) (v : Fin 13) :
    degN (Function.update (Function.update N c₁ M₁) c₂ M₂) v +
      (if matchedIn (N c₁) v then 1 else 0) + (if matchedIn (N c₂) v then 1 else 0) =
    degN N v + (if matchedIn M₁ v then 1 else 0) + (if matchedIn M₂ v then 1 else 0) := by
  have h1 := degN_update N c₁ M₁ v
  have h2 := degN_update (Function.update N c₁ M₁) c₂ M₂ v
  rw [Function.update_of_ne hc12.symm] at h2
  omega

/-- Direct two-color update validity (allows moving an edge from `N c₂` into `M₁`!). -/
lemma validOn_update2_direct {L : Finset (Finset (Fin 13))} {c3 : ↥(L3 L) → Fin 7}
    {S : Finset (Fin 7)} {N : Fin 7 → Finset (Finset (Fin 13))} (hV : ValidOn L c3 S N)
    {c₁ c₂ : Fin 7} (hc₁S : c₁ ∈ S) (hc₂S : c₂ ∈ S) (hc12 : c₁ ≠ c₂)
    {M₁ M₂ : Finset (Finset (Fin 13))} (hM₁ : IsMatch L c3 c₁ M₁) (hM₂ : IsMatch L c3 c₂ M₂)
    (hM12 : Disjoint M₁ M₂)
    (hd1 : ∀ c' : Fin 7, c' ≠ c₁ → c' ≠ c₂ → Disjoint M₁ (N c'))
    (hd2 : ∀ c' : Fin 7, c' ≠ c₁ → c' ≠ c₂ → Disjoint M₂ (N c')) :
    ValidOn L c3 S (Function.update (Function.update N c₁ M₁) c₂ M₂) where
  matchAt := fun x => by
    by_cases h2 : x = c₂
    · subst h2; simpa using hM₂
    · rw [Function.update_of_ne h2]
      by_cases h1 : x = c₁
      · subst h1; simpa using hM₁
      · rw [Function.update_of_ne h1]; exact hV.matchAt x
  pdisj := fun a b hab => by
    by_cases ha2 : a = c₂
    · subst ha2; rw [Function.update_self, Function.update_of_ne hab.symm]
      by_cases hb1 : b = c₁
      · subst hb1; rw [Function.update_self]; exact hM12.symm
      · rw [Function.update_of_ne hb1]; exact hd2 b hb1 hab.symm
    · by_cases hb2 : b = c₂
      · subst hb2; rw [Function.update_self, Function.update_of_ne hab]
        by_cases ha1 : a = c₁
        · subst ha1; rw [Function.update_self]; exact hM12
        · rw [Function.update_of_ne ha1]; exact (hd2 a ha1 hab).symm
      · rw [Function.update_of_ne ha2, Function.update_of_ne hb2]
        by_cases ha1 : a = c₁
        · subst ha1; rw [Function.update_self, Function.update_of_ne hab.symm]
          exact hd1 b hab.symm hb2
        · by_cases hb1 : b = c₁
          · subst hb1; rw [Function.update_self, Function.update_of_ne hab]
            exact (hd1 a hab ha2).symm
          · rw [Function.update_of_ne ha1, Function.update_of_ne hb1]
            exact hV.pdisj a b hab
  supp := fun x hx => by
    have h2 : x ≠ c₂ := fun h => hx (h ▸ hc₂S)
    have h1 : x ≠ c₁ := fun h => hx (h ▸ hc₁S)
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
    exact hV.supp x hx

/-- Helper for `extend_two_big_10` when `|D| = 5`, `D ⊆ Fc c`, `M_in = ∅`, and `b₁ ∩ D = ∅`. -/
lemma big10_no_r0_b1_empty (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 C6 N)
    {c c' : Fin 7} (hcC6 : c ∈ C6) (hc'C6 : c' ∈ C6) (hcc' : c ≠ c')
    (hct1 : (triplesOf L c3 c).card = 1) (hc't1 : (triplesOf L c3 c').card = 1)
    (hopt_big : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c → x ≠ c' → N' x = N x) →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N' ≤
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N)
    (hopt_m : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c → x ≠ c' → N' x = N x) →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N' =
      scoreOn (Dset L) (fun v => if v ∈ Dset L then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) N →
      totalEdges N ≤ totalEdges N')
    {u : Fin 13} (huD : u ∈ Dset L)
    (hu_lt : degN N u < 2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0))
    (huFc : u ∈ Fc L c3 c) (hu_unm : ¬ matchedIn (N c) u)
    (hD5 : (Dset L).card = 5) (hDFc : Dset L ⊆ Fc L c3 c)
    (hDz : ∀ z ∈ (Dset L).erase u, matchedIn (N c) z ∧
      degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0))
    (hMout : ∀ e ∈ N c, ∃ z ∈ (Dset L).erase u, ∃ w ∉ Dset L, e = {z, w})
    (hb1empty : b₁ ∩ Dset L = ∅) :
    False := by
  let D := Dset L
  let need : Fin 13 → ℕ := fun v =>
    if v ∈ D then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0
  have hd3_2 := all_d3_eq_two_of_card_D5 L b₁ hL3 hb₁L hb₁4 hb3 hdeg hD5
  have hv_nb1 : ∀ v ∈ D, v ∉ b₁ := fun v hv hb => by
    have hm : v ∈ b₁ ∩ D := mem_inter.mpr ⟨hb, hv⟩
    rw [hb1empty] at hm; simp at hm
  have hneed2 : ∀ v ∈ D, need v = 2 := fun v hv => by
    change (if v ∈ D then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0) = 2
    rw [if_pos hv, if_neg (fun h => hv_nb1 v hv h.2)]
    have := hd3_2 v hv; dsimp [defV]; omega
  have hFc10 : (Fc L c3 c).card = 10 := by
    have := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 hcC6; omega
  have hFc'10 : (Fc L c3 c').card = 10 := by
    have := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 hc'C6; omega
  have hopt_c : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c → N' x = N x) →
      scoreOn D need N' ≤ scoreOn D need N := fun N' hV' hs' =>
    hopt_big N' hV' fun x hx hxc _ => hs' x hx hxc
  have hopt_c' : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c' → N' x = N x) →
      scoreOn D need N' ≤ scoreOn D need N := fun N' hV' hs' =>
    hopt_big N' hV' fun x hx _ hxc' => hs' x hx hxc'
  have hopt_mc' : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c' → N' x = N x) →
      scoreOn D need N' = scoreOn D need N → totalEdges N ≤ totalEdges N' := fun N' hV' hs' =>
    hopt_m N' hV' fun x hx _ hxc' => hs' x hx hxc'
  have hu_lt' : degN N u < need u := by rw [hneed2 u huD]; rw [if_neg (fun h => hv_nb1 u huD h.2)] at hu_lt; have := hd3_2 u huD; dsimp [defV] at hu_lt; omega
  let W := (Fc L c3 c \ D).filter (matchedIn (N c))
  have hW_mem : ∀ w, w ∈ W ↔ ∃ z ∈ D.erase u, ({w, z} : Finset (Fin 13)) ∈ N c := by
    intro w; constructor
    · intro hw
      have hwNotD := (mem_sdiff.mp (mem_filter.mp hw).1).2
      obtain ⟨e, heNc, hwe⟩ := (mem_filter.mp hw).2
      obtain ⟨z, hzDe, w', _, rfl⟩ := hMout e heNc
      simp only [mem_insert, mem_singleton] at hwe
      have hww' : w = w' := hwe.resolve_left (fun h => hwNotD (h ▸ (mem_erase.mp hzDe).2))
      rw [hww']; exact ⟨z, hzDe, by rw [pair_comm]; exact heNc⟩
    · rintro ⟨z, hzDe, hwz⟩
      have hwFc : w ∈ Fc L c3 c := (hVN.matchAt c).inFc _ hwz (mem_insert_self _ _)
      obtain ⟨z', _, w', hw'D, heq⟩ := hMout {w, z} hwz
      have hne_wz : w ≠ z := fun h => by
        subst h; have hc := (mem_filter.mp ((hVN.matchAt c).sub hwz)).2; simp at hc
      have hmw : w ∈ ({z', w'} : Finset (Fin 13)) := heq ▸ mem_insert_self _ _
      simp only [mem_insert, mem_singleton] at hmw
      have hwNotD : w ∉ D := by
        rcases hmw with rfl | rfl
        · have hmz : z ∈ ({w, w'} : Finset (Fin 13)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hmz
          exact (hw'D ((hmz.resolve_left hne_wz.symm) ▸ (mem_erase.mp hzDe).2)).elim
        · exact hw'D
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwFc, hwNotD⟩, ⟨{w, z}, hwz, mem_insert_self _ _⟩⟩
  have hW4 : W.card = 4 := by
    have hex : ∀ z ∈ D.erase u, ∃ w ∈ W, ({z, w} : Finset (Fin 13)) ∈ N c := fun z hz => by
      obtain ⟨w, _, hzw⟩ := partner_of_matched (hVN.matchAt c) (hDz z hz).1
      exact ⟨w, (hW_mem w).mpr ⟨z, hz, by rw [pair_comm]; exact hzw⟩, hzw⟩
    choose! p hp using hex
    have hbij : (D.erase u).card = W.card := by
      refine card_bij (fun z _ => p z) (fun z hz => (hp z hz).1) ?_ ?_
      · intro z₁ hz₁ z₂ hz₂ heq
        exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hp z₁ hz₁).2)
          (by rw [pair_comm, heq]; exact (hp z₂ hz₂).2)
      · intro w hw
        obtain ⟨z, hzDe, hwz⟩ := (hW_mem w).mp hw
        exact ⟨z, hzDe, partner_unique (hVN.matchAt c) (hp z hzDe).2 (by rw [pair_comm]; exact hwz)⟩
    rw [card_erase_of_mem huD, hD5] at hbij; omega
  have hW_sub : W ⊆ Fc L c3 c \ D := filter_subset _ _
  have hU_card : ((Fc L c3 c \ D) \ W).card = 1 := by
    rw [card_sdiff_of_subset hW_sub, card_sdiff_of_subset hDFc, hFc10, hD5, hW4]
  obtain ⟨y₀, hy₀_eq⟩ := card_eq_one.mp hU_card
  have hy₀_mem : y₀ ∈ (Fc L c3 c \ D) \ W := by rw [hy₀_eq]; exact mem_singleton_self y₀
  have hy₀Fc : y₀ ∈ Fc L c3 c := (mem_sdiff.mp (mem_sdiff.mp hy₀_mem).1).1
  have hy₀D : y₀ ∉ D := (mem_sdiff.mp (mem_sdiff.mp hy₀_mem).1).2
  have hy₀W : y₀ ∉ W := (mem_sdiff.mp hy₀_mem).2
  have hy₀_unm : ¬ matchedIn (N c) y₀ := fun hm =>
    hy₀W (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy₀Fc, hy₀D⟩, hm⟩)
  have hRu_eq : availNExcept L c3 N c u = availN L c3 N c u := by
    ext w; simp only [availNExcept, availN, mem_filter]
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun c'' hc'' => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun c'' _ => h2 c''⟩⟩
    by_cases hcc : c'' = c
    · rw [hcc] at hc''; exact hu_unm ⟨{u, w}, hc'', mem_insert_self _ _⟩
    · exact h2 c'' hcc hc''
  have hRu_subW : availNExcept L c3 N c u ⊆ W := by
    intro w hw; rw [hRu_eq] at hw
    obtain ⟨z, hzu, _, hwz, hzcrit⟩ := op12_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
      (mem_inter.mp (mem_filter.mp hw).1).1 (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2
    exact (hW_mem w).mpr ⟨z, mem_erase.mpr ⟨hzu, hzcrit.1⟩, hwz⟩
  have hRu_ge4 := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
    hVN hcC6 hct1 huD (by rw [if_neg hu_unm]; omega)
  rw [if_neg (fun h => hv_nb1 u huD h.1)] at hRu_ge4
  have hRu_eq_W : availNExcept L c3 N c u = W :=
    eq_of_subset_of_card_le hRu_subW (by omega)
  -- Therefore EVERY v ∈ D has availNExcept v = W!
  have hall_av_W : ∀ v ∈ D, availNExcept L c3 N c v = W := by
    intro v hv
    have hsub : availNExcept L c3 N c v ⊆ W := by
      by_cases hvu : v = u
      · subst hvu; exact hRu_subW
      · obtain ⟨w, _, hvw⟩ := partner_of_matched (hVN.matchAt c) (hDz v (mem_erase.mpr ⟨hvu, hv⟩)).1
        have hwW : w ∈ W := (hW_mem w).mpr ⟨v, mem_erase.mpr ⟨hvu, hv⟩, by rw [pair_comm]; exact hvw⟩
        have hwRu : w ∈ availNExcept L c3 N c u := hRu_eq_W.symm ▸ hwW
        intro y hy
        by_cases hyw : y = w
        · exact hyw ▸ hwW
        · by_cases hyu : y = u
          · exfalso
            have hvRu : v ∈ availNExcept L c3 N c u :=
              mem_filter.mpr ⟨mem_inter.mpr ⟨mem_N2_symm L (hyu ▸ (mem_inter.mp (mem_filter.mp hy).1).1), hDFc hv⟩,
                fun c'' hc'' hmem => (mem_filter.mp hy).2 c'' hc'' (by rw [pair_comm, hyu]; exact hmem)⟩
            exact (mem_sdiff.mp (hW_sub (hRu_subW hvRu))).2 hv
          · have hw_free : ∀ c'' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c'' := by
              rw [hRu_eq] at hwRu; exact (mem_filter.mp hwRu).2
            have hvy_free : ∀ c'' : Fin 7, ({v, y} : Finset (Fin 13)) ∉ N c'' := fun c'' hc'' => by
              by_cases hcc : c'' = c
              · rw [hcc] at hc''
                exact hyw (partner_unique (hVN.matchAt c) hc'' hvw)
              · exact (mem_filter.mp hy).2 c'' hcc hc''
            obtain ⟨q, hqu, _, _, _, hyq, hqcrit⟩ := op34_matched_crit hVN hcC6 hopt_c huD hu_lt' huFc hu_unm
              (mem_inter.mp (mem_filter.mp hwRu).1).1 (mem_inter.mp (mem_filter.mp hwRu).1).2 hw_free
              (by rw [pair_comm]; exact hvw)
              (mem_inter.mp (mem_filter.mp hy).1).1 (mem_inter.mp (mem_filter.mp hy).1).2 hyu hyw hvy_free
            exact (hW_mem y).mpr ⟨q, mem_erase.mpr ⟨hqu, hqcrit.1⟩, hyq⟩
    have hge4 : 4 ≤ (availNExcept L c3 N c v).card := by
      have h1 := card_availNExcept_big10 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
        hVN hcC6 hct1 hv (by
          by_cases hvu : v = u
          · subst hvu; rw [if_neg hu_unm]; omega
          · have h2 := hDz v (mem_erase.mpr ⟨hvu, hv⟩); rw [if_pos h2.1]; omega)
      rwa [if_neg (fun h => hv_nb1 v hv h.1)] at h1
    exact eq_of_subset_of_card_le hsub (by omega)
  -- CONSEQUENCES for every v ∈ D:
  -- (a) ALL 5 vertices of (insert y₀ D).erase v are NOT in availNExcept v;
  --     since v ∉ b₁ has |univ.erase v \ N2 v| = 4 and deg_{N \ {c}}(v) ≤ 1:
  --     EVERY x ∉ insert y₀ D lies in N2 L v AND ∀ c'' ≠ c, {v, x} ∉ N c''!!
  have hall_out_free : ∀ v ∈ D, ∀ x : Fin 13, x ∉ insert y₀ D →
      x ∈ N2 L v ∧ ∀ c'' : Fin 7, c'' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c'' := by
    intro v hv
    let FreeV := (N2 L v).filter fun x => ∀ c'' : Fin 7, c'' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c''
    have hBad_sub : (insert y₀ D).erase v ⊆ univ.erase v \ FreeV := fun x hx => by
      have hxv := (mem_erase.mp hx).1
      have hxI := (mem_erase.mp hx).2
      have hxFc : x ∈ Fc L c3 c := by rcases mem_insert.mp hxI with rfl | hxD; exact hy₀Fc; exact hDFc hxD
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, mem_univ _⟩, fun hxF => ?_⟩
      have hxAv : x ∈ availNExcept L c3 N c v :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hxF).1, hxFc⟩, (mem_filter.mp hxF).2⟩
      rw [hall_av_W v hv] at hxAv
      rcases mem_insert.mp hxI with rfl | hxD
      · exact hy₀W hxAv
      · exact (mem_sdiff.mp (hW_sub hxAv)).2 hxD
    have hcard_I : ((insert y₀ D).erase v).card = 5 := by
      rw [card_erase_of_mem (mem_insert_of_mem hv), card_insert_of_notMem hy₀D, hD5]
    have hFreeV_ge : 7 ≤ FreeV.card := by
      have hN2f := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 v
      rw [if_neg (hv_nb1 v hv), hd3_2 v hv] at hN2f
      have hpart := card_filter_add_card_filter_not (s := N2 L v)
        (fun x => ∀ c'' : Fin 7, c'' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c'')
      have hdeg_ex : degN N v - (if matchedIn (N c) v then 1 else 0) ≤ 1 := by
        by_cases hvu : v = u
        · subst hvu; rw [if_neg hu_unm]; have := hneed2 v hv; omega
        · have h1 := hDz v (mem_erase.mpr ⟨hvu, hv⟩)
          rw [if_pos h1.1]; rw [if_neg (fun h => hv_nb1 v hv h.2)] at h1; have := hd3_2 v hv; dsimp [defV] at h1; omega
      have hused_le : ((N2 L v).filter fun x =>
          ¬ ∀ c'' : Fin 7, c'' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c'').card ≤ 1 := by
        have hex : ∀ x ∈ (N2 L v).filter (fun x =>
            ¬ ∀ c'' : Fin 7, c'' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c''),
            ∃ c'' : Fin 7, c'' ≠ c ∧ ({v, x} : Finset (Fin 13)) ∈ N c'' := fun x hx => by
          have h := (mem_filter.mp hx).2; push Not at h; exact h
        choose! f hf using hex
        have hinj : ((N2 L v).filter fun x =>
            ¬ ∀ c'' : Fin 7, c'' ≠ c → ({v, x} : Finset (Fin 13)) ∉ N c'').card ≤
            ((univ.filter fun c'' : Fin 7 => matchedIn (N c'') v).erase c).card := by
          refine card_le_card_of_injOn f (fun x hx => mem_erase.mpr
            ⟨(hf x hx).1, mem_filter.mpr ⟨mem_univ _, ⟨{v, x}, (hf x hx).2, mem_insert_self _ _⟩⟩⟩) ?_
          intro x₁ hx₁ x₂ hx₂ heq
          exact partner_unique (hVN.matchAt (f x₁)) (hf x₁ hx₁).2 (heq ▸ (hf x₂ hx₂).2)
        have her : ((univ.filter fun c'' : Fin 7 => matchedIn (N c'') v).erase c).card +
            (if matchedIn (N c) v then 1 else 0) = degN N v := by
          by_cases hm : matchedIn (N c) v
          · have h1 : c ∈ univ.filter fun c'' : Fin 7 => matchedIn (N c'') v := mem_filter.mpr ⟨mem_univ _, hm⟩
            rw [if_pos hm, card_erase_of_mem h1]; have := card_pos.mpr ⟨c, h1⟩; dsimp only [degN]; omega
          · have hnot : c ∉ univ.filter fun c'' : Fin 7 => matchedIn (N c'') v := fun h => hm (mem_filter.mp h).2
            rw [if_neg hm, erase_eq_of_notMem hnot]; dsimp only [degN]; omega
        omega
      change FreeV.card + _ = (N2 L v).card at hpart; omega
    have hcard_rhs : (univ.erase v \ FreeV).card ≤ 5 := by
      have hsub : FreeV ⊆ univ.erase v := fun x hx =>
        mem_erase.mpr ⟨mem_N2_ne L (mem_filter.mp hx).1, mem_univ _⟩
      rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      omega
    have heq : (insert y₀ D).erase v = univ.erase v \ FreeV :=
      eq_of_subset_of_card_le hBad_sub (by omega)
    intro x hxnot
    have hxv : x ≠ v := fun h => hxnot (h ▸ mem_insert_of_mem hv)
    have hxF : x ∈ FreeV := by
      by_contra hnot
      have hm : x ∈ univ.erase v \ FreeV := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, mem_univ _⟩, hnot⟩
      rw [← heq] at hm
      exact hxnot (mem_erase.mp hm).2
    exact ⟨(mem_filter.mp hxF).1, (mem_filter.mp hxF).2⟩
  -- Hence EVERY edge of N c' lies inside insert y₀ D!
  have hNc'_in_I : ∀ e ∈ N c', e ⊆ insert y₀ D := by
    intro e he
    have heL2 := (hVN.matchAt c').sub he
    obtain ⟨a, ha⟩ := card_pos.mp (by have := (mem_filter.mp heL2).2; omega : 0 < e.card)
    obtain ⟨b, hab, rfl⟩ := edge_eq_pair_of_mem heL2 ha
    have hcr := no_noncrit_edge hVN hc'C6 hopt_c' hopt_mc' he
    rcases hcr with ⟨haD, _⟩ | ⟨hbD, _⟩
    · refine insert_subset (mem_insert_of_mem haD) (singleton_subset_iff.mpr ?_)
      by_contra hbnot
      exact (hall_out_free a haD b hbnot).2 c' hcc'.symm he
    · refine insert_subset ?_ (singleton_subset_iff.mpr (mem_insert_of_mem hbD))
      by_contra hanot
      exact (hall_out_free b hbD a hanot).2 c' hcc'.symm (by rw [pair_comm]; exact he)
  -- Pick two distinct vertices w₁', w₂' ∈ Fc c' \ insert y₀ D (card ≥ 10 - 6 = 4 ≥ 2)!
  let Out' := Fc L c3 c' \ insert y₀ D
  have hOut'_ge4 : 4 ≤ Out'.card := by
    have h1 := card_sdiff_add_card_inter (Fc L c3 c') (insert y₀ D)
    have h2 : (Fc L c3 c' ∩ insert y₀ D).card ≤ (insert y₀ D).card := card_le_card inter_subset_right
    have h3 : (insert y₀ D).card = 6 := by rw [card_insert_of_notMem hy₀D, hD5]
    change Out'.card + (Fc L c3 c' ∩ insert y₀ D).card = (Fc L c3 c').card at h1
    omega
  obtain ⟨w₁', hw₁', _, _, _⟩ := one_lt_card.mp (by omega : 1 < Out'.card)
  have hw₁'Fc : w₁' ∈ Fc L c3 c' := (mem_sdiff.mp hw₁').1
  have hw₁'not : w₁' ∉ insert y₀ D := (mem_sdiff.mp hw₁').2
  have hw₁'_unm' : ¬ matchedIn (N c') w₁' := fun ⟨e, he, hm⟩ => hw₁'not (hNc'_in_I e he hm)
  have hpick2 : ∀ a b : Fin 13, ∃ p₁ p₂, p₁ ≠ p₂ ∧ p₁ ∈ Out' ∧ p₂ ∈ Out' ∧
      p₁ ≠ a ∧ p₁ ≠ b ∧ p₂ ≠ a ∧ p₂ ≠ b := fun a b => by
    have hc : 2 ≤ ((Out'.erase a).erase b).card := by
      have h1 : Out'.card - 1 ≤ (Out'.erase a).card := Nat.sub_le_of_le_add (by
        by_cases hm : a ∈ Out'; · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega)
      have h2 : (Out'.erase a).card - 1 ≤ ((Out'.erase a).erase b).card := Nat.sub_le_of_le_add (by
        by_cases hm : b ∈ Out'.erase a; · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega)
      omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := one_lt_card.mp (by omega : 1 < ((Out'.erase a).erase b).card)
    exact ⟨p₁, p₂, hp12, (mem_erase.mp (mem_erase.mp hp₁).2).2, (mem_erase.mp (mem_erase.mp hp₂).2).2,
      (mem_erase.mp (mem_erase.mp hp₁).2).1, (mem_erase.mp hp₁).1,
      (mem_erase.mp (mem_erase.mp hp₂).2).1, (mem_erase.mp hp₂).1⟩
  -- Now split on u ∈ Fc c' vs u ∉ Fc c'!
  by_cases huFc' : u ∈ Fc L c3 c'
  · by_cases hum' : matchedIn (N c') u
    · obtain ⟨x, hxu, hux⟩ := partner_of_matched (hVN.matchAt c') hum'
      have hxI : x ∈ insert y₀ D := hNc'_in_I {u, x} hux (mem_insert_of_mem (mem_singleton_self _))
      have huxL2 : ({u, x} : Finset (Fin 13)) ∈ L2 L := (hVN.matchAt c').sub hux
      rcases mem_insert.mp hxI with hxy₀ | hxD
      · subst x
        -- x = y₀: replace {u, y₀} in N c' with {u, w₁'}, add {u, y₀} to N c!
        let M' := insert ({u, w₁'} : Finset (Fin 13)) ((N c').erase {u, y₀})
        let M := insert ({u, y₀} : Finset (Fin 13)) (N c)
        let N' := Function.update (Function.update N c M) c' M'
        have hM : IsMatch L c3 c M := isMatch_insert (hVN.matchAt c) huxL2 huFc hy₀Fc hu_unm hy₀_unm
        have hM' : IsMatch L c3 c' M' := isMatch_insert (isMatch_erase (hVN.matchAt c') _)
          (mem_filter.mp (hall_out_free u huD w₁' hw₁'not).1).2 huFc' hw₁'Fc
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hux u]; intro h; exact h.2.1 rfl)
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hux w₁']; intro h; exact hw₁'_unm' h.1)
        have hne_uw : ({u, y₀} : Finset (Fin 13)) ≠ {u, w₁'} := fun h => by
          have hm : w₁' ∈ ({u, y₀} : Finset (Fin 13)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          simp only [mem_insert, mem_singleton] at hm
          exact hm.elim (fun h' => hw₁'not (h' ▸ mem_insert_of_mem huD)) (fun h' => hw₁'not (h' ▸ mem_insert_self _ _))
        have hM12 : Disjoint M M' := disjoint_left.mpr fun e heM heM' => by
          rcases mem_insert.mp heM with rfl | heNc <;> rcases mem_insert.mp heM' with h' | heNc'
          · exact hne_uw h'
          · exact (mem_erase.mp heNc').1 rfl
          · exact hu_unm ⟨e, heNc, h'.symm ▸ mem_insert_self _ _⟩
          · exact disjoint_left.mp (hVN.pdisj c c' hcc') heNc (mem_erase.mp heNc').2
        have hV' : ValidOn L c3 C6 N' := validOn_update2_direct hVN hcC6 hc'C6 hcc' hM hM' hM12
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM heN => by
            rcases mem_insert.mp heM with rfl | heNc
            · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) hux heN
            · exact disjoint_left.mp (hVN.pdisj c c'' hc''1.symm) heNc heN)
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM' heN => by
            rcases mem_insert.mp heM' with rfl | heNc'
            · exact (hall_out_free u huD w₁' hw₁'not).2 c'' hc''1 heN
            · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) (mem_erase.mp heNc').2 heN)
        have hlt : scoreOn D need N < scoreOn D need N' := by
          refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt' ?_ ?_
          · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) + (if matchedIn (N c') u then 1 else 0) =
                degN N u + (if matchedIn M u then 1 else 0) + (if matchedIn M' u then 1 else 0) :=
              degN_update2 N hcc' M M' u
            have hm1 : matchedIn M u := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
            have hm2 : matchedIn M' u := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
            rw [if_neg hu_unm, if_pos hum', if_pos hm1, if_pos hm2] at hd; omega
          · intro v hvD hvu
            have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) + (if matchedIn (N c') v then 1 else 0) =
                degN N v + (if matchedIn M v then 1 else 0) + (if matchedIn M' v then 1 else 0) :=
              degN_update2 N hcc' M M' v
            have hvy : v ≠ y₀ := fun h => hy₀D (h ▸ hvD)
            have h1 : matchedIn (N c) v → matchedIn M v := fun h => (matchedIn_insert_pair _ _ _ _).mpr (Or.inl h)
            have h2 : matchedIn (N c') v → matchedIn M' v := fun h =>
              (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_erase_pair (hVN.matchAt c') hux v).mpr ⟨h, hvu, hvy⟩))
            by_cases ha : matchedIn (N c) v <;> by_cases hb : matchedIn (N c') v
            · rw [if_pos ha, if_pos hb, if_pos (h1 ha), if_pos (h2 hb)] at hd; omega
            · rw [if_pos ha, if_neg hb, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_pos hb, if_pos (h2 hb)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_neg hb] at hd; split_ifs at hd <;> omega
        have hle : scoreOn D need N' ≤ scoreOn D need N := hopt_big N' hV' fun a _ ha1 ha2 => by
          change Function.update (Function.update N c M) c' M' a = N a
          rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
        omega
      · -- x ∈ D.erase u: {x, w_x} ∈ N c! Pick p₁, p₂ ∈ Out' avoiding w_x;
        -- replace {u, x} in N c' with {u, p₁}, {x, p₂}; replace {x, w_x} in N c with {u, x}!
        obtain ⟨wx, hwx_ne, hxwx⟩ := partner_of_matched (hVN.matchAt c) (hDz x (mem_erase.mpr ⟨hxu, hxD⟩)).1
        obtain ⟨p₁, p₂, hp12, hp₁O, hp₂O, hp₁wx, _, hp₂wx, _⟩ := hpick2 wx wx
        have hp₁Fc' : p₁ ∈ Fc L c3 c' := (mem_sdiff.mp hp₁O).1
        have hp₁not : p₁ ∉ insert y₀ D := (mem_sdiff.mp hp₁O).2
        have hp₂Fc' : p₂ ∈ Fc L c3 c' := (mem_sdiff.mp hp₂O).1
        have hp₂not : p₂ ∉ insert y₀ D := (mem_sdiff.mp hp₂O).2
        have hp₁_unm' : ¬ matchedIn (N c') p₁ := fun ⟨e, he, hm⟩ => hp₁not (hNc'_in_I e he hm)
        have hp₂_unm' : ¬ matchedIn (N c') p₂ := fun ⟨e, he, hm⟩ => hp₂not (hNc'_in_I e he hm)
        have hxFc' : x ∈ Fc L c3 c' := (hVN.matchAt c').inFc _ hux (mem_insert_of_mem (mem_singleton_self _))
        let M'₁ := (N c').erase {u, x}
        let M'₂ := insert ({u, p₁} : Finset (Fin 13)) M'₁
        let M' := insert ({x, p₂} : Finset (Fin 13)) M'₂
        let M := insert ({u, x} : Finset (Fin 13)) ((N c).erase {x, wx})
        let N' := Function.update (Function.update N c M) c' M'
        have hM : IsMatch L c3 c M := isMatch_insert (isMatch_erase (hVN.matchAt c) _) huxL2 huFc (hDFc hxD)
          (by rw [matchedIn_erase_pair (hVN.matchAt c) hxwx u]; intro h; exact hu_unm h.1)
          (by rw [matchedIn_erase_pair (hVN.matchAt c) hxwx x]; intro h; exact h.2.1 rfl)
        have hM'₁ : IsMatch L c3 c' M'₁ := isMatch_erase (hVN.matchAt c') _
        have hM'₂ : IsMatch L c3 c' M'₂ := isMatch_insert hM'₁
          (mem_filter.mp (hall_out_free u huD p₁ hp₁not).1).2 huFc' hp₁Fc'
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hux u]; intro h; exact h.2.1 rfl)
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hux p₁]; intro h; exact hp₁_unm' h.1)
        have hM' : IsMatch L c3 c' M' := isMatch_insert hM'₂
          (mem_filter.mp (hall_out_free x hxD p₂ hp₂not).1).2 hxFc' hp₂Fc'
          (by rw [matchedIn_insert_pair, matchedIn_erase_pair (hVN.matchAt c') hux x]
              rintro (h | h | h); exact h.2.2 rfl; exact hxu h; exact hp₁not (h ▸ mem_insert_of_mem hxD))
          (by rw [matchedIn_insert_pair, matchedIn_erase_pair (hVN.matchAt c') hux p₂]
              rintro (h | h | h); exact hp₂_unm' h.1; exact hp₂not (h ▸ mem_insert_of_mem huD); exact hp12.symm h)
        have hM12 : Disjoint M M' := disjoint_left.mpr fun e heM heM' => by
          rcases mem_insert.mp heM with rfl | heNc
          · rcases mem_insert.mp heM' with h1 | heM'₂
            · have hm : p₂ ∈ ({u, x} : Finset (Fin 13)) := h1 ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hm
              exact hm.elim (fun h => hp₂not (h ▸ mem_insert_of_mem huD)) (fun h => hp₂not (h ▸ mem_insert_of_mem hxD))
            · rcases mem_insert.mp heM'₂ with h2 | heNc'
              · have hm : p₁ ∈ ({u, x} : Finset (Fin 13)) := h2 ▸ mem_insert_of_mem (mem_singleton_self _)
                simp only [mem_insert, mem_singleton] at hm
                exact hm.elim (fun h => hp₁not (h ▸ mem_insert_of_mem huD)) (fun h => hp₁not (h ▸ mem_insert_of_mem hxD))
              · exact (mem_erase.mp heNc').1 rfl
          · have heNc0 := (mem_erase.mp heNc).2
            rcases mem_insert.mp heM' with rfl | heM'₂
            · exact hp₂wx (partner_unique (hVN.matchAt c) heNc0 hxwx)
            · rcases mem_insert.mp heM'₂ with rfl | heNc'
              · exact hu_unm ⟨{u, p₁}, heNc0, mem_insert_self _ _⟩
              · exact disjoint_left.mp (hVN.pdisj c c' hcc') heNc0 (mem_erase.mp heNc').2
        have hV' : ValidOn L c3 C6 N' := validOn_update2_direct hVN hcC6 hc'C6 hcc' hM hM' hM12
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM heN => by
            rcases mem_insert.mp heM with rfl | heNc
            · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) hux heN
            · exact disjoint_left.mp (hVN.pdisj c c'' hc''1.symm) (mem_erase.mp heNc).2 heN)
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM' heN => by
            rcases mem_insert.mp heM' with rfl | heM'₂
            · exact (hall_out_free x hxD p₂ hp₂not).2 c'' hc''1 heN
            · rcases mem_insert.mp heM'₂ with rfl | heNc'
              · exact (hall_out_free u huD p₁ hp₁not).2 c'' hc''1 heN
              · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) (mem_erase.mp heNc').2 heN)
        have hwxD : wx ∉ D := (mem_sdiff.mp (hW_sub ((hW_mem wx).mpr
          ⟨x, mem_erase.mpr ⟨hxu, hxD⟩, by rw [pair_comm]; exact hxwx⟩))).2
        have hlt : scoreOn D need N < scoreOn D need N' := by
          refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt' ?_ ?_
          · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) + (if matchedIn (N c') u then 1 else 0) =
                degN N u + (if matchedIn M u then 1 else 0) + (if matchedIn M' u then 1 else 0) :=
              degN_update2 N hcc' M M' u
            have hm1 : matchedIn M u := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
            have hm2 : matchedIn M' u := (matchedIn_insert_pair _ _ _ _).mpr
              (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))))
            rw [if_neg hu_unm, if_pos hum', if_pos hm1, if_pos hm2] at hd; omega
          · intro v hvD hvu
            have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) + (if matchedIn (N c') v then 1 else 0) =
                degN N v + (if matchedIn M v then 1 else 0) + (if matchedIn M' v then 1 else 0) :=
              degN_update2 N hcc' M M' v
            have hvwx : v ≠ wx := fun h => hwxD (h ▸ hvD)
            have h1 : matchedIn (N c) v → matchedIn M v := fun h => by
              by_cases hvx : v = x
              · subst hvx; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
              · exact (matchedIn_insert_pair _ _ _ _).mpr
                  (Or.inl ((matchedIn_erase_pair (hVN.matchAt c) hxwx v).mpr ⟨h, hvx, hvwx⟩))
            have h2 : matchedIn (N c') v → matchedIn M' v := fun h => by
              by_cases hvx : v = x
              · subst hvx; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
              · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr
                  (Or.inl ((matchedIn_erase_pair (hVN.matchAt c') hux v).mpr ⟨h, hvu, hvx⟩))))
            by_cases ha : matchedIn (N c) v <;> by_cases hb : matchedIn (N c') v
            · rw [if_pos ha, if_pos hb, if_pos (h1 ha), if_pos (h2 hb)] at hd; omega
            · rw [if_pos ha, if_neg hb, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_pos hb, if_pos (h2 hb)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_neg hb] at hd; split_ifs at hd <;> omega
        have hle : scoreOn D need N' ≤ scoreOn D need N := hopt_big N' hV' fun a _ ha1 ha2 => by
          change Function.update (Function.update N c M) c' M' a = N a
          rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
        omega
    · -- u ∈ Fc c' and u is UNMATCHED in N c': just add {u, w₁'} to N c'!
      obtain ⟨z, _, _, hwz, _⟩ := op12_matched_crit hVN hc'C6 hopt_c' huD hu_lt' huFc' hum'
        (hall_out_free u huD w₁' hw₁'not).1 hw₁'Fc (fun c'' hc'' => by
          by_cases hcc : c'' = c
          · rw [hcc] at hc''; exact hu_unm ⟨{u, w₁'}, hc'', mem_insert_self _ _⟩
          · exact (hall_out_free u huD w₁' hw₁'not).2 c'' hcc hc'')
      exact hw₁'_unm' ⟨{w₁', z}, hwz, mem_insert_self _ _⟩
  · -- u ∉ Fc c': pick z ∈ (D.erase u) ∩ Fc c' (exists since |D \ {u}| = 4 and |T_{c'}| = 3!)
    have hD_Fc'_pos : 0 < ((D.erase u) ∩ Fc L c3 c').card := by
      have h1 := card_union_add_card_inter (D.erase u) (Fc L c3 c')
      have hu_n : (D.erase u ∪ Fc L c3 c').card ≤ 12 := by
        have hsub : D.erase u ∪ Fc L c3 c' ⊆ univ.erase u := fun x hx =>
          mem_erase.mpr ⟨by rcases mem_union.mp hx with h | h; exact (mem_erase.mp h).1; exact fun he => huFc' (he ▸ h), mem_univ _⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin])
      rw [card_erase_of_mem huD, hD5, hFc'10] at h1
      omega
    obtain ⟨z, hz⟩ := card_pos.mp hD_Fc'_pos
    have hzDe : z ∈ D.erase u := (mem_inter.mp hz).1
    have hzu : z ≠ u := (mem_erase.mp hzDe).1
    have hzD : z ∈ D := (mem_erase.mp hzDe).2
    have hzFc' : z ∈ Fc L c3 c' := (mem_inter.mp hz).2
    obtain ⟨wz, hwz_ne, hzwz⟩ := partner_of_matched (hVN.matchAt c) (hDz z hzDe).1
    have hwzW : wz ∈ W := (hW_mem wz).mpr ⟨z, hzDe, by rw [pair_comm]; exact hzwz⟩
    have hwzD : wz ∉ D := (mem_sdiff.mp (hW_sub hwzW)).2
    have hwzRu : wz ∈ availNExcept L c3 N c u := hRu_eq_W.symm ▸ hwzW
    have huwzL2 : ({u, wz} : Finset (Fin 13)) ∈ L2 L := (mem_filter.mp (mem_inter.mp (mem_filter.mp hwzRu).1).1).2
    have hwzFc : wz ∈ Fc L c3 c := (mem_inter.mp (mem_filter.mp hwzRu).1).2
    have huwz_free : ∀ c'' : Fin 7, ({u, wz} : Finset (Fin 13)) ∉ N c'' := by
      rw [hRu_eq] at hwzRu; exact (mem_filter.mp hwzRu).2
    by_cases hzm' : matchedIn (N c') z
    · obtain ⟨x, hxz, hzx⟩ := partner_of_matched (hVN.matchAt c') hzm'
      have hxI : x ∈ insert y₀ D := hNc'_in_I {z, x} hzx (mem_insert_of_mem (mem_singleton_self _))
      have hzxL2 : ({z, x} : Finset (Fin 13)) ∈ L2 L := (hVN.matchAt c').sub hzx
      have hxFc' : x ∈ Fc L c3 c' := (hVN.matchAt c').inFc _ hzx (mem_insert_of_mem (mem_singleton_self _))
      have hxu : x ≠ u := fun h => huFc' (h ▸ hxFc')
      rcases mem_insert.mp hxI with hxy₀ | hxD
      · subst x
        -- x = y₀: pick p₁ ∈ Out' avoiding wz; replace {z, y₀} in N c' by {z, p₁},
        -- replace {z, wz} in N c by {u, wz} and {z, y₀}!
        obtain ⟨p₁, _, _, hp₁O, _, hp₁wz, _, _, _⟩ := hpick2 wz wz
        have hp₁Fc' : p₁ ∈ Fc L c3 c' := (mem_sdiff.mp hp₁O).1
        have hp₁not : p₁ ∉ insert y₀ D := (mem_sdiff.mp hp₁O).2
        have hp₁_unm' : ¬ matchedIn (N c') p₁ := fun ⟨e, he, hm⟩ => hp₁not (hNc'_in_I e he hm)
        let M' := insert ({z, p₁} : Finset (Fin 13)) ((N c').erase {z, y₀})
        let M₁ := (N c).erase {z, wz}
        let M₂ := insert ({u, wz} : Finset (Fin 13)) M₁
        let M := insert ({z, y₀} : Finset (Fin 13)) M₂
        let N' := Function.update (Function.update N c M) c' M'
        have hM₁ : IsMatch L c3 c M₁ := isMatch_erase (hVN.matchAt c) _
        have hM₂ : IsMatch L c3 c M₂ := isMatch_insert hM₁ huwzL2 huFc hwzFc
          (by rw [matchedIn_erase_pair (hVN.matchAt c) hzwz u]; intro h; exact hu_unm h.1)
          (by rw [matchedIn_erase_pair (hVN.matchAt c) hzwz wz]; intro h; exact h.2.2 rfl)
        have hM : IsMatch L c3 c M := isMatch_insert hM₂ hzxL2 (hDFc hzD) hy₀Fc
          (by rw [matchedIn_insert_pair, matchedIn_erase_pair (hVN.matchAt c) hzwz z]
              rintro (h | h | h); exact h.2.1 rfl; exact hzu h; exact hwzD (h ▸ hzD))
          (by rw [matchedIn_insert_pair, matchedIn_erase_pair (hVN.matchAt c) hzwz y₀]
              rintro (h | h | h); exact hy₀_unm h.1; exact hxu h; exact hy₀W (h ▸ hwzW))
        have hM' : IsMatch L c3 c' M' := isMatch_insert (isMatch_erase (hVN.matchAt c') _)
          (mem_filter.mp (hall_out_free z hzD p₁ hp₁not).1).2 hzFc' hp₁Fc'
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hzx z]; intro h; exact h.2.1 rfl)
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hzx p₁]; intro h; exact hp₁_unm' h.1)
        have hM12 : Disjoint M M' := disjoint_left.mpr fun e heM heM' => by
          rcases mem_insert.mp heM with rfl | heM₂
          · rcases mem_insert.mp heM' with h1 | heNc'
            · have hm : p₁ ∈ ({z, y₀} : Finset (Fin 13)) := h1 ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hm
              exact hm.elim (fun h => hp₁not (h ▸ mem_insert_of_mem hzD)) (fun h => hp₁not (h ▸ mem_insert_self _ _))
            · exact (mem_erase.mp heNc').1 rfl
          · rcases mem_insert.mp heM₂ with rfl | heNc
            · rcases mem_insert.mp heM' with h1 | heNc'
              · have hm : u ∈ ({z, p₁} : Finset (Fin 13)) := h1.symm ▸ mem_insert_self _ _
                simp only [mem_insert, mem_singleton] at hm
                exact hm.elim hzu.symm (fun h => hp₁not (h ▸ mem_insert_of_mem huD))
              · exact huwz_free c' (mem_erase.mp heNc').2
            · rcases mem_insert.mp heM' with rfl | heNc'
              · exact hp₁wz (partner_unique (hVN.matchAt c) (mem_erase.mp heNc).2 hzwz)
              · exact disjoint_left.mp (hVN.pdisj c c' hcc') (mem_erase.mp heNc).2 (mem_erase.mp heNc').2
        have hV' : ValidOn L c3 C6 N' := validOn_update2_direct hVN hcC6 hc'C6 hcc' hM hM' hM12
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM heN => by
            rcases mem_insert.mp heM with rfl | heM₂
            · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) hzx heN
            · rcases mem_insert.mp heM₂ with rfl | heNc
              · exact huwz_free c'' heN
              · exact disjoint_left.mp (hVN.pdisj c c'' hc''1.symm) (mem_erase.mp heNc).2 heN)
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM' heN => by
            rcases mem_insert.mp heM' with rfl | heNc'
            · exact (hall_out_free z hzD p₁ hp₁not).2 c'' hc''1 heN
            · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) (mem_erase.mp heNc').2 heN)
        have hlt : scoreOn D need N < scoreOn D need N' := by
          refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt' ?_ ?_
          · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) + (if matchedIn (N c') u then 1 else 0) =
                degN N u + (if matchedIn M u then 1 else 0) + (if matchedIn M' u then 1 else 0) :=
              degN_update2 N hcc' M M' u
            have hu_unm' : ¬ matchedIn (N c') u := fun ⟨e, he, hm⟩ => huFc' ((hVN.matchAt c').inFc e he hm)
            have hm1 : matchedIn M u := (matchedIn_insert_pair _ _ _ _).mpr
              (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))))
            rw [if_neg hu_unm, if_neg hu_unm', if_pos hm1] at hd; split_ifs at hd <;> omega
          · intro v hvD hvu
            have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) + (if matchedIn (N c') v then 1 else 0) =
                degN N v + (if matchedIn M v then 1 else 0) + (if matchedIn M' v then 1 else 0) :=
              degN_update2 N hcc' M M' v
            have hvy : v ≠ y₀ := fun h => hy₀D (h ▸ hvD)
            have hvwz : v ≠ wz := fun h => hwzD (h ▸ hvD)
            have h1 : matchedIn (N c) v → matchedIn M v := fun h => by
              by_cases hvz : v = z
              · subst hvz; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
              · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr
                  (Or.inl ((matchedIn_erase_pair (hVN.matchAt c) hzwz v).mpr ⟨h, hvz, hvwz⟩))))
            have h2 : matchedIn (N c') v → matchedIn M' v := fun h => by
              by_cases hvz : v = z
              · subst hvz; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
              · exact (matchedIn_insert_pair _ _ _ _).mpr
                  (Or.inl ((matchedIn_erase_pair (hVN.matchAt c') hzx v).mpr ⟨h, hvz, hvy⟩))
            by_cases ha : matchedIn (N c) v <;> by_cases hb : matchedIn (N c') v
            · rw [if_pos ha, if_pos hb, if_pos (h1 ha), if_pos (h2 hb)] at hd; omega
            · rw [if_pos ha, if_neg hb, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_pos hb, if_pos (h2 hb)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_neg hb] at hd; split_ifs at hd <;> omega
        have hle : scoreOn D need N' ≤ scoreOn D need N := hopt_big N' hV' fun a _ ha1 ha2 => by
          change Function.update (Function.update N c M) c' M' a = N a
          rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
        omega
      · -- x ∈ D.erase u (with x ≠ z): {x, wx} ∈ N c! Pick p₁, p₂ ∈ Out' avoiding wz, wx!
        -- replace {z, x} in N c' with {z, p₁}, {x, p₂}; replace {z, wz}, {x, wx} in N c with {u, wz}, {z, x}!
        obtain ⟨wx, hwx_ne, hxwx⟩ := partner_of_matched (hVN.matchAt c) (hDz x (mem_erase.mpr ⟨hxu, hxD⟩)).1
        have hwxW : wx ∈ W := (hW_mem wx).mpr ⟨x, mem_erase.mpr ⟨hxu, hxD⟩, by rw [pair_comm]; exact hxwx⟩
        have hwxD : wx ∉ D := (mem_sdiff.mp (hW_sub hwxW)).2
        have hne_zx_edges : ({x, wx} : Finset (Fin 13)) ≠ {z, wz} := fun h => by
          have hm : x ∈ ({z, wz} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
          simp only [mem_insert, mem_singleton] at hm
          exact hm.elim hxz (fun h' => hwzD (h' ▸ hxD))
        have hwzwx : wz ≠ wx := fun h =>
          disjoint_left.mp ((hVN.matchAt c).disj _ hxwx _ hzwz hne_zx_edges)
            (h ▸ mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        obtain ⟨p₁, p₂, hp12, hp₁O, hp₂O, hp₁wz, hp₁wx, hp₂wz, hp₂wx⟩ := hpick2 wz wx
        have hp₁Fc' : p₁ ∈ Fc L c3 c' := (mem_sdiff.mp hp₁O).1
        have hp₁not : p₁ ∉ insert y₀ D := (mem_sdiff.mp hp₁O).2
        have hp₂Fc' : p₂ ∈ Fc L c3 c' := (mem_sdiff.mp hp₂O).1
        have hp₂not : p₂ ∉ insert y₀ D := (mem_sdiff.mp hp₂O).2
        have hp₁_unm' : ¬ matchedIn (N c') p₁ := fun ⟨e, he, hm⟩ => hp₁not (hNc'_in_I e he hm)
        have hp₂_unm' : ¬ matchedIn (N c') p₂ := fun ⟨e, he, hm⟩ => hp₂not (hNc'_in_I e he hm)
        let M'₁ := (N c').erase {z, x}
        let M'₂ := insert ({z, p₁} : Finset (Fin 13)) M'₁
        let M' := insert ({x, p₂} : Finset (Fin 13)) M'₂
        let M₁ := (N c).erase {z, wz}
        let M₂ := M₁.erase {x, wx}
        let M₃ := insert ({u, wz} : Finset (Fin 13)) M₂
        let M := insert ({z, x} : Finset (Fin 13)) M₃
        let N' := Function.update (Function.update N c M) c' M'
        have hM₁ : IsMatch L c3 c M₁ := isMatch_erase (hVN.matchAt c) _
        have hxwx₁ : ({x, wx} : Finset (Fin 13)) ∈ M₁ := mem_erase.mpr ⟨hne_zx_edges, hxwx⟩
        have hM₂ : IsMatch L c3 c M₂ := isMatch_erase hM₁ _
        have hm₂ : ∀ v, matchedIn M₂ v ↔ matchedIn (N c) v ∧ v ≠ z ∧ v ≠ wz ∧ v ≠ x ∧ v ≠ wx := fun v => by
          rw [matchedIn_erase_pair hM₁ hxwx₁ v, matchedIn_erase_pair (hVN.matchAt c) hzwz v]
          exact ⟨fun ⟨⟨h, h1, h2⟩, h3, h4⟩ => ⟨h, h1, h2, h3, h4⟩,
            fun ⟨h, h1, h2, h3, h4⟩ => ⟨⟨h, h1, h2⟩, h3, h4⟩⟩
        have hM₃ : IsMatch L c3 c M₃ := isMatch_insert hM₂ huwzL2 huFc hwzFc
          (by rw [hm₂]; intro h; exact hu_unm h.1) (by rw [hm₂]; intro h; exact h.2.2.1 rfl)
        have hM : IsMatch L c3 c M := isMatch_insert hM₃ hzxL2 (hDFc hzD) (hDFc hxD)
          (by rw [matchedIn_insert_pair, hm₂]; rintro (h | h | h); exact h.2.1 rfl; exact hzu h; exact hwzD (h ▸ hzD))
          (by rw [matchedIn_insert_pair, hm₂]; rintro (h | h | h); exact h.2.2.2.1 rfl; exact hxu h; exact hwzD (h ▸ hxD))
        have hM'₁ : IsMatch L c3 c' M'₁ := isMatch_erase (hVN.matchAt c') _
        have hM'₂ : IsMatch L c3 c' M'₂ := isMatch_insert hM'₁
          (mem_filter.mp (hall_out_free z hzD p₁ hp₁not).1).2 hzFc' hp₁Fc'
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hzx z]; intro h; exact h.2.1 rfl)
          (by rw [matchedIn_erase_pair (hVN.matchAt c') hzx p₁]; intro h; exact hp₁_unm' h.1)
        have hM' : IsMatch L c3 c' M' := isMatch_insert hM'₂
          (mem_filter.mp (hall_out_free x hxD p₂ hp₂not).1).2 hxFc' hp₂Fc'
          (by rw [matchedIn_insert_pair, matchedIn_erase_pair (hVN.matchAt c') hzx x]
              rintro (h | h | h); exact h.2.2 rfl; exact hxz h; exact hp₁not (h ▸ mem_insert_of_mem hxD))
          (by rw [matchedIn_insert_pair, matchedIn_erase_pair (hVN.matchAt c') hzx p₂]
              rintro (h | h | h); exact hp₂_unm' h.1; exact hp₂not (h ▸ mem_insert_of_mem hzD); exact hp12.symm h)
        have hM12 : Disjoint M M' := disjoint_left.mpr fun e heM heM' => by
          rcases mem_insert.mp heM with rfl | heM₃
          · rcases mem_insert.mp heM' with h1 | heM'₂
            · have hm : p₂ ∈ ({z, x} : Finset (Fin 13)) := h1 ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at hm
              exact hm.elim (fun h => hp₂not (h ▸ mem_insert_of_mem hzD)) (fun h => hp₂not (h ▸ mem_insert_of_mem hxD))
            · rcases mem_insert.mp heM'₂ with h2 | heNc'
              · have hm : p₁ ∈ ({z, x} : Finset (Fin 13)) := h2 ▸ mem_insert_of_mem (mem_singleton_self _)
                simp only [mem_insert, mem_singleton] at hm
                exact hm.elim (fun h => hp₁not (h ▸ mem_insert_of_mem hzD)) (fun h => hp₁not (h ▸ mem_insert_of_mem hxD))
              · exact (mem_erase.mp heNc').1 rfl
          · rcases mem_insert.mp heM₃ with rfl | heM₂
            · rcases mem_insert.mp heM' with h1 | heM'₂
              · have hm : u ∈ ({x, p₂} : Finset (Fin 13)) := h1.symm ▸ mem_insert_self _ _
                simp only [mem_insert, mem_singleton] at hm
                exact hm.elim hxu.symm (fun h => hp₂not (h ▸ mem_insert_of_mem huD))
              · rcases mem_insert.mp heM'₂ with h2 | heNc'
                · have hm : u ∈ ({z, p₁} : Finset (Fin 13)) := h2.symm ▸ mem_insert_self _ _
                  simp only [mem_insert, mem_singleton] at hm
                  exact hm.elim hzu.symm (fun h => hp₁not (h ▸ mem_insert_of_mem huD))
                · exact huwz_free c' (mem_erase.mp heNc').2
            · have heNc0 := (mem_erase.mp (mem_erase.mp heM₂).2).2
              rcases mem_insert.mp heM' with rfl | heM'₂
              · exact hp₂wx (partner_unique (hVN.matchAt c) heNc0 hxwx)
              · rcases mem_insert.mp heM'₂ with rfl | heNc'
                · exact hp₁wz (partner_unique (hVN.matchAt c) heNc0 hzwz)
                · exact disjoint_left.mp (hVN.pdisj c c' hcc') heNc0 (mem_erase.mp heNc').2
        have hV' : ValidOn L c3 C6 N' := validOn_update2_direct hVN hcC6 hc'C6 hcc' hM hM' hM12
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM heN => by
            rcases mem_insert.mp heM with rfl | heM₃
            · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) hzx heN
            · rcases mem_insert.mp heM₃ with rfl | heM₂
              · exact huwz_free c'' heN
              · exact disjoint_left.mp (hVN.pdisj c c'' hc''1.symm) (mem_erase.mp (mem_erase.mp heM₂).2).2 heN)
          (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM' heN => by
            rcases mem_insert.mp heM' with rfl | heM'₂
            · exact (hall_out_free x hxD p₂ hp₂not).2 c'' hc''1 heN
            · rcases mem_insert.mp heM'₂ with rfl | heNc'
              · exact (hall_out_free z hzD p₁ hp₁not).2 c'' hc''1 heN
              · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) (mem_erase.mp heNc').2 heN)
        have hlt : scoreOn D need N < scoreOn D need N' := by
          refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt' ?_ ?_
          · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) + (if matchedIn (N c') u then 1 else 0) =
                degN N u + (if matchedIn M u then 1 else 0) + (if matchedIn M' u then 1 else 0) :=
              degN_update2 N hcc' M M' u
            have hu_unm' : ¬ matchedIn (N c') u := fun ⟨e, he, hm⟩ => huFc' ((hVN.matchAt c').inFc e he hm)
            have hm1 : matchedIn M u := (matchedIn_insert_pair _ _ _ _).mpr
              (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))))
            rw [if_neg hu_unm, if_neg hu_unm', if_pos hm1] at hd; split_ifs at hd <;> omega
          · intro v hvD _
            have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) + (if matchedIn (N c') v then 1 else 0) =
                degN N v + (if matchedIn M v then 1 else 0) + (if matchedIn M' v then 1 else 0) :=
              degN_update2 N hcc' M M' v
            have hvwz : v ≠ wz := fun h => hwzD (h ▸ hvD)
            have hvwx : v ≠ wx := fun h => hwxD (h ▸ hvD)
            have h1 : matchedIn (N c) v → matchedIn M v := fun h => by
              by_cases hvz : v = z
              · subst hvz; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
              · by_cases hvx : v = x
                · subst hvx; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
                · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr
                    (Or.inl ((hm₂ v).mpr ⟨h, hvz, hvwz, hvx, hvwx⟩))))
            have h2 : matchedIn (N c') v → matchedIn M' v := fun h => by
              by_cases hvz : v = z
              · subst hvz; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))))
              · by_cases hvx : v = x
                · subst hvx; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
                · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_insert_pair _ _ _ _).mpr
                    (Or.inl ((matchedIn_erase_pair (hVN.matchAt c') hzx v).mpr ⟨h, hvz, hvx⟩))))
            by_cases ha : matchedIn (N c) v <;> by_cases hb : matchedIn (N c') v
            · rw [if_pos ha, if_pos hb, if_pos (h1 ha), if_pos (h2 hb)] at hd; omega
            · rw [if_pos ha, if_neg hb, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_pos hb, if_pos (h2 hb)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_neg hb] at hd; split_ifs at hd <;> omega
        have hle : scoreOn D need N' ≤ scoreOn D need N := hopt_big N' hV' fun a _ ha1 ha2 => by
          change Function.update (Function.update N c M) c' M' a = N a
          rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
        omega
    · -- z is UNMATCHED in N c': replace {z, wz} in N c with {u, wz}, add {z, p₁} to N c'!
      obtain ⟨p₁, _, _, hp₁O, _, hp₁wz, _, _, _⟩ := hpick2 wz wz
      have hp₁Fc' : p₁ ∈ Fc L c3 c' := (mem_sdiff.mp hp₁O).1
      have hp₁not : p₁ ∉ insert y₀ D := (mem_sdiff.mp hp₁O).2
      have hp₁_unm' : ¬ matchedIn (N c') p₁ := fun ⟨e, he, hm⟩ => hp₁not (hNc'_in_I e he hm)
      let M' := insert ({z, p₁} : Finset (Fin 13)) (N c')
      let M := insert ({u, wz} : Finset (Fin 13)) ((N c).erase {z, wz})
      let N' := Function.update (Function.update N c M) c' M'
      have hM : IsMatch L c3 c M := isMatch_insert (isMatch_erase (hVN.matchAt c) _) huwzL2 huFc hwzFc
        (by rw [matchedIn_erase_pair (hVN.matchAt c) hzwz u]; intro h; exact hu_unm h.1)
        (by rw [matchedIn_erase_pair (hVN.matchAt c) hzwz wz]; intro h; exact h.2.2 rfl)
      have hM' : IsMatch L c3 c' M' := isMatch_insert (hVN.matchAt c')
        (mem_filter.mp (hall_out_free z hzD p₁ hp₁not).1).2 hzFc' hp₁Fc' hzm' hp₁_unm'
      have hM12 : Disjoint M M' := disjoint_left.mpr fun e heM heM' => by
        rcases mem_insert.mp heM with rfl | heNc
        · rcases mem_insert.mp heM' with h1 | heNc'
          · have hm : u ∈ ({z, p₁} : Finset (Fin 13)) := h1.symm ▸ mem_insert_self _ _
            simp only [mem_insert, mem_singleton] at hm
            exact hm.elim hzu.symm (fun h => hp₁not (h ▸ mem_insert_of_mem huD))
          · exact huwz_free c' heNc'
        · rcases mem_insert.mp heM' with rfl | heNc'
          · exact hp₁wz (partner_unique (hVN.matchAt c) (mem_erase.mp heNc).2 hzwz)
          · exact disjoint_left.mp (hVN.pdisj c c' hcc') (mem_erase.mp heNc).2 heNc'
      have hV' : ValidOn L c3 C6 N' := validOn_update2_direct hVN hcC6 hc'C6 hcc' hM hM' hM12
        (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM heN => by
          rcases mem_insert.mp heM with rfl | heNc
          · exact huwz_free c'' heN
          · exact disjoint_left.mp (hVN.pdisj c c'' hc''1.symm) (mem_erase.mp heNc).2 heN)
        (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e heM' heN => by
          rcases mem_insert.mp heM' with rfl | heNc'
          · exact (hall_out_free z hzD p₁ hp₁not).2 c'' hc''1 heN
          · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) heNc' heN)
      have hlt : scoreOn D need N < scoreOn D need N' := by
        refine scoreOn_strict_of_pointwise D need N N' u huD hu_lt' ?_ ?_
        · have hd : degN N' u + (if matchedIn (N c) u then 1 else 0) + (if matchedIn (N c') u then 1 else 0) =
              degN N u + (if matchedIn M u then 1 else 0) + (if matchedIn M' u then 1 else 0) :=
            degN_update2 N hcc' M M' u
          have hu_unm' : ¬ matchedIn (N c') u := fun ⟨e, he, hm⟩ => huFc' ((hVN.matchAt c').inFc e he hm)
          have hm1 : matchedIn M u := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
          rw [if_neg hu_unm, if_neg hu_unm', if_pos hm1] at hd; split_ifs at hd <;> omega
        · intro v hvD _
          have hd : degN N' v + (if matchedIn (N c) v then 1 else 0) + (if matchedIn (N c') v then 1 else 0) =
              degN N v + (if matchedIn M v then 1 else 0) + (if matchedIn M' v then 1 else 0) :=
            degN_update2 N hcc' M M' v
          have hvwz : v ≠ wz := fun h => hwzD (h ▸ hvD)
          by_cases hvz : v = z
          · subst hvz
            have hm1 : matchedIn (N c) v := ⟨{v, wz}, hzwz, mem_insert_self _ _⟩
            have hm2 : matchedIn M' v := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
            rw [if_pos hm1, if_neg hzm', if_pos hm2] at hd; split_ifs at hd <;> omega
          · have h1 : matchedIn (N c) v → matchedIn M v := fun h =>
              (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_erase_pair (hVN.matchAt c) hzwz v).mpr ⟨h, hvz, hvwz⟩))
            have h2 : matchedIn (N c') v → matchedIn M' v := fun h =>
              (matchedIn_insert_pair _ _ _ _).mpr (Or.inl h)
            by_cases ha : matchedIn (N c) v <;> by_cases hb : matchedIn (N c') v
            · rw [if_pos ha, if_pos hb, if_pos (h1 ha), if_pos (h2 hb)] at hd; omega
            · rw [if_pos ha, if_neg hb, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_pos hb, if_pos (h2 hb)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_neg hb] at hd; split_ifs at hd <;> omega
      have hle : scoreOn D need N' ≤ scoreOn D need N := hopt_big N' hV' fun a _ ha1 ha2 => by
        change Function.update (Function.update N c M) c' M' a = N a
        rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
      omega

/-- Part 1B main theorem: Pattern B two-big-color extension. -/
lemma extend_two_big_10 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L)
    (hB2 : (BIG L c3).card = 2)
    (hB1t : ∀ c ∈ BIG L c3, (triplesOf L c3 c).card = 1)
    (N₀ : Fin 7 → Finset (Finset (Fin 13)))
    (hV₀ : ValidOn L c3 (SMALL L c3) N₀)
    (hcov₀ : ∀ v ∈ Dset L,
      (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v ≤ degN N₀ v) :
    ∃ N : Fin 7 → Finset (Finset (Fin 13)),
      ValidOn L c3 C6 N ∧
      ∀ v ∈ Dset L, 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) ≤ degN N v := by
  let D := Dset L
  let need : Fin 13 → ℕ := fun v =>
    if v ∈ D then 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) else 0
  obtain ⟨c₁, c₂, hc12, hBpair⟩ := card_eq_two.mp hB2
  have hc₁B : c₁ ∈ BIG L c3 := by rw [hBpair]; simp
  have hc₂B : c₂ ∈ BIG L c3 := by rw [hBpair]; simp
  have hc₁C6 : c₁ ∈ C6 := (mem_filter.mp hc₁B).1
  have hc₂C6 : c₂ ∈ C6 := (mem_filter.mp hc₂B).1
  have hV₀C6 : ValidOn L c3 C6 N₀ :=
    { matchAt := hV₀.matchAt
      pdisj := hV₀.pdisj
      supp := fun c hc => hV₀.supp c (fun h => hc (mem_filter.mp h).1) }
  let P : (Fin 7 → Finset (Finset (Fin 13))) → Prop :=
    fun N => ValidOn L c3 C6 N ∧ ∀ x : Fin 7, x ≠ c₁ → x ≠ c₂ → N x = N₀ x
  have hB : ∀ N, P N → totalEdges N ≤ 1000 := fun N hN =>
    (totalEdges_le_bound hN.1).trans (by
      have hL2 : (L2 L).card ≤ 78 := by
        have h1 : (L2 L).card ≤ ((univ : Finset (Fin 13)).powersetCard 2).card :=
          card_le_card fun e he => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp he).2⟩
        rw [card_powersetCard, card_univ, Fintype.card_fin] at h1
        exact h1
      omega)
  obtain ⟨N, ⟨hVN, hNsame⟩, hopt_s, hopt_m⟩ :=
    exists_opt_family D need P hB ⟨N₀, hV₀C6, fun _ _ _ => rfl⟩
  refine ⟨N, hVN, fun u huD => ?_⟩
  by_contra hlt
  push Not at hlt
  -- Since degN N₀ u ≥ need u - bCount u and degN N u < need u, there is c ∈ BIG with u ∈ Fc c and ¬ matchedIn (N c) u!
  have hN₀_big : ∀ c ∈ BIG L c3, N₀ c = ∅ := fun c hc => hV₀.supp c (fun hS => by
    have := (mem_filter.mp hS).2; have := hB1t c hc; omega)
  have hdeg_split : degN N u = degN N₀ u + (if matchedIn (N c₁) u then 1 else 0) +
      (if matchedIn (N c₂) u then 1 else 0) := by
    have hupd : N = Function.update (Function.update N₀ c₁ (N c₁)) c₂ (N c₂) := by
      ext x
      by_cases h2 : x = c₂
      · subst h2; simp
      · rw [Function.update_of_ne h2]
        by_cases h1 : x = c₁
        · subst h1; simp
        · rw [Function.update_of_ne h1, hNsame x h1 h2]
    have hd := degN_update2 N₀ hc12 (N c₁) (N c₂) u
    rw [← hupd, hN₀_big c₁ hc₁B, hN₀_big c₂ hc₂B] at hd
    have hn : ¬ matchedIn (∅ : Finset (Finset (Fin 13))) u := by simp [matchedIn]
    simp only [if_neg hn, add_zero] at hd
    exact hd
  have hcov_u := hcov₀ u huD
  have hbCount_eq : bCount L c3 u = (if u ∈ Fc L c3 c₁ then 1 else 0) +
      (if u ∈ Fc L c3 c₂ then 1 else 0) := by
    dsimp only [bCount]; rw [hBpair]
    by_cases h1 : u ∈ Fc L c3 c₁ <;> by_cases h2 : u ∈ Fc L c3 c₂
    · rw [if_pos h1, if_pos h2, filter_insert, if_pos h1, filter_singleton, if_pos h2, card_pair hc12]
    · rw [if_pos h1, if_neg h2, filter_insert, if_pos h1, filter_singleton, if_neg h2,
          card_insert_of_notMem (notMem_empty _), card_empty]
    · rw [if_neg h1, if_pos h2, filter_insert, if_neg h1, filter_singleton, if_pos h2, card_singleton]
    · rw [if_neg h1, if_neg h2, filter_insert, if_neg h1, filter_singleton, if_neg h2, card_empty]
  have hex_c : ∃ c c', c ≠ c' ∧ ({c, c'} : Finset (Fin 7)) = BIG L c3 ∧
      u ∈ Fc L c3 c ∧ ¬ matchedIn (N c) u := by
    by_cases h1 : u ∈ Fc L c3 c₁ ∧ ¬ matchedIn (N c₁) u
    · exact ⟨c₁, c₂, hc12, hBpair.symm, h1.1, h1.2⟩
    · by_cases h2 : u ∈ Fc L c3 c₂ ∧ ¬ matchedIn (N c₂) u
      · exact ⟨c₂, c₁, hc12.symm, (pair_comm c₂ c₁).trans hBpair.symm, h2.1, h2.2⟩
      · exfalso
        have ha : (if u ∈ Fc L c3 c₁ then 1 else 0) ≤ (if matchedIn (N c₁) u then 1 else 0) := by
          by_cases hf : u ∈ Fc L c3 c₁
          · have hm : matchedIn (N c₁) u := by by_contra hn; exact h1 ⟨hf, hn⟩
            rw [if_pos hf, if_pos hm]
          · rw [if_neg hf]; omega
        have hb : (if u ∈ Fc L c3 c₂ then 1 else 0) ≤ (if matchedIn (N c₂) u then 1 else 0) := by
          by_cases hf : u ∈ Fc L c3 c₂
          · have hm : matchedIn (N c₂) u := by by_contra hn; exact h2 ⟨hf, hn⟩
            rw [if_pos hf, if_pos hm]
          · rw [if_neg hf]; omega
        omega
  obtain ⟨c, c', hcc', hcc'_eq, huFc, hu_unm⟩ := hex_c
  have hcB : c ∈ BIG L c3 := hcc'_eq ▸ mem_insert_self _ _
  have hc'B : c' ∈ BIG L c3 := hcc'_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hcC6 : c ∈ C6 := (mem_filter.mp hcB).1
  have hc'C6 : c' ∈ C6 := (mem_filter.mp hc'B).1
  have hopt_big' : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c → x ≠ c' → N' x = N x) →
      scoreOn D need N' ≤ scoreOn D need N := fun N' hV' hs' => by
    refine hopt_s N' ⟨hV', fun x hx1 hx2 => ?_⟩
    have hxB : x ∉ BIG L c3 := by rw [hBpair]; simp [hx1, hx2]
    have hxc : x ≠ c := fun h => hxB (h ▸ hcB)
    have hxc' : x ≠ c' := fun h => hxB (h ▸ hc'B)
    by_cases hxC6 : x ∈ C6
    · exact (hs' x hxC6 hxc hxc').trans (hNsame x hx1 hx2)
    · rw [hV'.supp x hxC6, hV₀C6.supp x hxC6]
  have hopt_m' : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c → x ≠ c' → N' x = N x) →
      scoreOn D need N' = scoreOn D need N → totalEdges N ≤ totalEdges N' := fun N' hV' hs' => by
    refine hopt_m N' ⟨hV', fun x hx1 hx2 => ?_⟩
    have hxB : x ∉ BIG L c3 := by rw [hBpair]; simp [hx1, hx2]
    have hxc : x ≠ c := fun h => hxB (h ▸ hcB)
    have hxc' : x ≠ c' := fun h => hxB (h ▸ hc'B)
    by_cases hxC6 : x ∈ C6
    · exact (hs' x hxC6 hxc hxc').trans (hNsame x hx1 hx2)
    · rw [hV'.supp x hxC6, hV₀C6.supp x hxC6]
  have hopt_c : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c → N' x = N x) →
      scoreOn D need N' ≤ scoreOn D need N := fun N' hV' hs' =>
    hopt_big' N' hV' fun x hx hxc _ => hs' x hx hxc
  have hopt_mc : ∀ N', ValidOn L c3 C6 N' → (∀ x ∈ C6, x ≠ c → N' x = N x) →
      scoreOn D need N' = scoreOn D need N → totalEdges N ≤ totalEdges N' := fun N' hV' hs' =>
    hopt_m' N' hV' fun x hx hxc _ => hs' x hx hxc
  -- Check |Crit_c.erase u|: if ≤ 3, done by big10_no_crit_le3!
  let Cset := (D.erase u).filter fun z => matchedIn (N c) z ∧
    degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0)
  by_cases hC3 : Cset.card ≤ 3
  · exact big10_no_crit_le3 L b₁ hsize hlin hcov hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
      (fun h => (mem_inter.mp (hs_inD h)).1) hVN hcC6 (hB1t c hcB) hopt_c huD hlt huFc hu_unm hC3
  · -- |Cset| = 4, so |D| = 5, Cset = D.erase u, D ⊆ Fc c, and EVERY edge of N c hits D.erase u!
    have huD' : u ∈ D := huD
    have hD5_le : D.card ≤ 5 := card_Dset_le_five L b₁ hL3 hb₁L hb₁4 hb3 hdeg
    have hC_le : Cset.card ≤ (D.erase u).card := card_le_card (filter_subset _ _)
    have hDe_eq : (D.erase u).card + 1 = D.card := by
      rw [card_erase_of_mem huD']; have := card_pos.mpr ⟨u, huD'⟩; omega
    have hD5 : D.card = 5 := by omega
    have hC4 : Cset.card = 4 := by omega
    have hCeq : Cset = D.erase u := eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_erase_of_mem huD, hD5]; omega)
    have hDz : ∀ z ∈ D.erase u, matchedIn (N c) z ∧
        degN N z ≤ 2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0) := fun z hz => by
      rw [← hCeq] at hz; exact (mem_filter.mp hz).2
    have hDFc : D ⊆ Fc L c3 c := fun v hv => by
      by_cases hvu : v = u
      · exact hvu ▸ huFc
      · obtain ⟨e, he, hve⟩ := (hDz v (mem_erase.mpr ⟨hvu, hv⟩)).1
        exact (hVN.matchAt c).inFc e he hve
    -- Every edge of N c has at least one endpoint in D.erase u (by no_noncrit_edge + hu_unm)!
    have hedge_hit : ∀ e ∈ N c, ∃ z ∈ D.erase u, ∃ w, w ≠ z ∧ e = {z, w} := fun e he => by
      have heL2 := (hVN.matchAt c).sub he
      obtain ⟨a, ha⟩ := card_pos.mp (by have := (mem_filter.mp heL2).2; omega : 0 < e.card)
      obtain ⟨b, hab, rfl⟩ := edge_eq_pair_of_mem heL2 ha
      have hcr := no_noncrit_edge hVN hcC6 hopt_c hopt_mc he
      rcases hcr with ⟨haD, _⟩ | ⟨hbD, _⟩
      · have hau : a ≠ u := fun h => hu_unm ⟨{a, b}, he, h ▸ mem_insert_self _ _⟩
        exact ⟨a, mem_erase.mpr ⟨hau, haD⟩, b, hab, rfl⟩
      · have hbu : b ≠ u := fun h => hu_unm ⟨{a, b}, he, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        exact ⟨b, mem_erase.mpr ⟨hbu, hbD⟩, a, hab.symm, pair_comm a b⟩
    let Min := (N c).filter fun e => e ⊆ D.erase u
    let Mout := (N c).filter fun e => ¬ e ⊆ D.erase u
    -- Count: 2 * Min.card + Mout.card = 4 (every vertex of D.erase u is in a unique edge of N c!)
    have hMin_le : 2 * Min.card ≤ 4 := by
      have hpw : (Min : Set (Finset (Fin 13))).PairwiseDisjoint id := fun e₁ h1 e₂ h2 hne =>
        (hVN.matchAt c).disj e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 hne
      have hsub : Min.biUnion id ⊆ D.erase u := biUnion_subset.mpr fun e he => (mem_filter.mp he).2
      have h1 := card_le_card hsub
      rw [card_biUnion hpw, card_erase_of_mem huD, hD5] at h1
      change ∑ e ∈ Min, e.card ≤ 4 at h1
      have h2 : ∑ e ∈ Min, e.card = 2 * Min.card := by
        calc ∑ e ∈ Min, e.card = ∑ _e ∈ Min, 2 := sum_congr rfl fun e he =>
              (mem_filter.mp ((hVN.matchAt c).sub (mem_filter.mp he).1)).2
          _ = 2 * Min.card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hMin_cases : Min.card = 0 ∨ Min.card = 1 ∨ Min.card = 2 := by omega
    rcases hMin_cases with hr0 | hr1 | hr2
    · -- r = 0: every edge of N c has 1 endpoint in D.erase u and 1 endpoint outside D!
      have hMout_all : ∀ e ∈ N c, ∃ z ∈ D.erase u, ∃ w ∉ D, e = {z, w} := fun e he => by
        obtain ⟨z, hzDe, w, hwz, rfl⟩ := hedge_hit e he
        refine ⟨z, hzDe, w, fun hwD => ?_, rfl⟩
        have hwu : w ≠ u := fun h => hu_unm ⟨{z, w}, he, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        have hsub : ({z, w} : Finset (Fin 13)) ⊆ D.erase u :=
          insert_subset hzDe (singleton_subset_iff.mpr (mem_erase.mpr ⟨hwu, hwD⟩))
        have hpos : 0 < Min.card := card_pos.mpr ⟨{z, w}, mem_filter.mpr ⟨he, hsub⟩⟩
        omega
      by_cases hb1ne : (b₁ ∩ D).Nonempty
      · exact big10_no_r0_b1_nonempty L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
          hs_inD hVN hcC6 (hB1t c hcB) hopt_c huD hlt huFc hu_unm hD5 hDFc hDz hMout_all hb1ne
      · exact big10_no_r0_b1_empty L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s
          hVN hcC6 hc'C6 hcc' (hB1t c hcB) (hB1t c' hc'B) hopt_big' hopt_m' huD hlt huFc hu_unm
          hD5 hDFc hDz hMout_all (not_nonempty_iff_eq_empty.mp hb1ne)
    · -- r = 1: extract {z₁, z₂} ∈ Min and the remaining two vertices z₃, z₄ ∈ D.erase u with partners w₃, w₄ ∉ D!
      obtain ⟨e12, he12_eq⟩ := card_eq_one.mp hr1
      have he12_mem : e12 ∈ Min := by rw [he12_eq]; exact mem_singleton_self e12
      have he12_Nc : e12 ∈ N c := (mem_filter.mp he12_mem).1
      have he12_sub : e12 ⊆ D.erase u := (mem_filter.mp he12_mem).2
      have he12_2 : e12.card = 2 := (mem_filter.mp ((hVN.matchAt c).sub he12_Nc)).2
      obtain ⟨z₁, z₂, h12, rfl⟩ := card_eq_two.mp he12_2
      have hz1De : z₁ ∈ D.erase u := he12_sub (mem_insert_self _ _)
      have hz2De : z₂ ∈ D.erase u := he12_sub (mem_insert_of_mem (mem_singleton_self _))
      have hrem2 : ((D.erase u) \ {z₁, z₂}).card = 2 := by
        rw [card_sdiff_of_subset he12_sub, card_erase_of_mem huD, hD5, card_pair h12]
      obtain ⟨z₃, z₄, h34, hrem_eq⟩ := card_eq_two.mp hrem2
      have hz3rem : z₃ ∈ (D.erase u) \ {z₁, z₂} := by rw [hrem_eq]; simp
      have hz4rem : z₄ ∈ (D.erase u) \ {z₁, z₂} := by rw [hrem_eq]; simp
      have hz3De : z₃ ∈ D.erase u := (mem_sdiff.mp hz3rem).1
      have hz4De : z₄ ∈ D.erase u := (mem_sdiff.mp hz4rem).1
      have h13 : z₁ ≠ z₃ := fun h => (mem_sdiff.mp hz3rem).2 (h ▸ mem_insert_self _ _)
      have h14 : z₁ ≠ z₄ := fun h => (mem_sdiff.mp hz4rem).2 (h ▸ mem_insert_self _ _)
      have h23 : z₂ ≠ z₃ := fun h => (mem_sdiff.mp hz3rem).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have h24 : z₂ ≠ z₄ := fun h => (mem_sdiff.mp hz4rem).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hDe_eq : D.erase u = {z₁, z₂, z₃, z₄} := by
        ext x
        constructor
        · intro hx
          by_cases hx12 : x ∈ ({z₁, z₂} : Finset (Fin 13))
          · simp only [mem_insert, mem_singleton] at hx12 ⊢; rcases hx12 with rfl | rfl <;> simp
          · have hxr : x ∈ (D.erase u) \ {z₁, z₂} := mem_sdiff.mpr ⟨hx, hx12⟩
            rw [hrem_eq] at hxr; simp only [mem_insert, mem_singleton] at hxr ⊢; rcases hxr with rfl | rfl <;> simp
        · intro hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨w₃, hw3_ne, he33⟩ := partner_of_matched (hVN.matchAt c) (hDz z₃ hz3De).1
      obtain ⟨w₄, hw4_ne, he44⟩ := partner_of_matched (hVN.matchAt c) (hDz z₄ hz4De).1
      have hw3D : w₃ ∉ D := fun hwD => by
        have hwu : w₃ ≠ u := fun h => hu_unm ⟨{z₃, w₃}, he33, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        have hsub : ({z₃, w₃} : Finset (Fin 13)) ⊆ D.erase u :=
          insert_subset hz3De (singleton_subset_iff.mpr (mem_erase.mpr ⟨hwu, hwD⟩))
        have hm : ({z₃, w₃} : Finset (Fin 13)) ∈ Min := mem_filter.mpr ⟨he33, hsub⟩
        rw [he12_eq, mem_singleton] at hm
        have hm3 : z₃ ∈ ({z₁, z₂} : Finset (Fin 13)) := hm ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hm3
        exact hm3.elim h13.symm h23.symm
      have hw4D : w₄ ∉ D := fun hwD => by
        have hwu : w₄ ≠ u := fun h => hu_unm ⟨{z₄, w₄}, he44, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
        have hsub : ({z₄, w₄} : Finset (Fin 13)) ⊆ D.erase u :=
          insert_subset hz4De (singleton_subset_iff.mpr (mem_erase.mpr ⟨hwu, hwD⟩))
        have hm : ({z₄, w₄} : Finset (Fin 13)) ∈ Min := mem_filter.mpr ⟨he44, hsub⟩
        rw [he12_eq, mem_singleton] at hm
        have hm4 : z₄ ∈ ({z₁, z₂} : Finset (Fin 13)) := hm ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at hm4
        exact hm4.elim h14.symm h24.symm
      have hNc_eq : N c = {{z₁, z₂}, {z₃, w₃}, {z₄, w₄}} := by
        ext e; constructor
        · intro he
          obtain ⟨z, hzDe, w, _, rfl⟩ := hedge_hit e he
          rw [hDe_eq] at hzDe; simp only [mem_insert, mem_singleton] at hzDe ⊢
          rcases hzDe with rfl | rfl | rfl | rfl
          · left; rw [partner_unique (hVN.matchAt c) he he12_Nc]
          · left; rw [partner_unique (hVN.matchAt c) he (by rw [pair_comm]; exact he12_Nc), pair_comm]
          · right; left; rw [partner_unique (hVN.matchAt c) he he33]
          · right; right; rw [partner_unique (hVN.matchAt c) he he44]
        · intro he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl <;> assumption
      exact big10_no_r1 L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s hs_inD
        hVN hcC6 (hB1t c hcB) hopt_c huD hlt huFc hu_unm hD5 hDz hDe_eq
        h12 h34 h13 h14 h23 h24 hw3D hw4D hNc_eq
    · -- r = 2: Min.biUnion id = D.erase u, so EVERY edge of N c lies in Min (otherwise its endpoint in D.erase u
      -- would already be covered by an edge in Min, contradicting matching disjointness)!
      have hpw : (Min : Set (Finset (Fin 13))).PairwiseDisjoint id := fun e₁ h1 e₂ h2 hne =>
        (hVN.matchAt c).disj e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 hne
      have hsub : Min.biUnion id ⊆ D.erase u := biUnion_subset.mpr fun e he => (mem_filter.mp he).2
      have hcard4 : (Min.biUnion id).card = 4 := by
        rw [card_biUnion hpw]
        calc ∑ e ∈ Min, e.card = ∑ _e ∈ Min, 2 := sum_congr rfl fun e he =>
              (mem_filter.mp ((hVN.matchAt c).sub (mem_filter.mp he).1)).2
          _ = 4 := by rw [sum_const, hr2]; norm_num
      have hbi_eq : Min.biUnion id = D.erase u :=
        eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem huD, hD5, hcard4])
      have hall_in : ∀ e ∈ N c, e ⊆ D.erase u := fun e he => by
        obtain ⟨z, hzDe, w, _, rfl⟩ := hedge_hit e he
        rw [← hbi_eq, mem_biUnion] at hzDe
        obtain ⟨e', he'Min, hze'⟩ := hzDe
        have heq : ({z, w} : Finset (Fin 13)) = e' := by
          by_contra hne
          exact disjoint_left.mp ((hVN.matchAt c).disj _ he e' (mem_filter.mp he'Min).1 hne)
            (mem_insert_self _ _) hze'
        rw [heq]; exact (mem_filter.mp he'Min).2
      exact big10_no_r2 L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s hs_inD
        hVN hcC6 (hB1t c hcB) hopt_c hopt_mc huD hlt huFc hu_unm hD5 hDFc hDz hall_in

/- ### Part 2: Small-color cover (`exists_small_cover`) and final assembly -/

abbrev freeSmall (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7) (v : Fin 13) : Finset (Fin 7) :=
  (SMALL L c3).filter fun c => v ∈ Fc L c3 c

lemma card_freeSmall_eq (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2)
    (v : Fin 13) :
    (freeSmall L c3 v).card + bCount L c3 v + d3 L v = 6 + (if v ∈ b₁ then 1 else 0) := by
  have hdisj : Disjoint (freeSmall L c3 v) ((BIG L c3).filter fun c => v ∈ Fc L c3 c) :=
    disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp (mem_filter.mp h1).1).2
      have := (mem_filter.mp (mem_filter.mp h2).1).2
      omega
  have hun : freeSmall L c3 v ∪ (BIG L c3).filter (fun c => v ∈ Fc L c3 c) =
      C6.filter fun c => v ∈ Fc L c3 c := by
    ext c; simp only [freeSmall, SMALL, BIG, mem_union, mem_filter]
    constructor
    · rintro (⟨⟨hc, _⟩, hv⟩ | ⟨⟨hc, _⟩, hv⟩) <;> exact ⟨hc, hv⟩
    · rintro ⟨hc, hv⟩
      have hle := hbal c
      by_cases h2 : (triplesOf L c3 c).card = 2
      · exact Or.inl ⟨⟨hc, h2⟩, hv⟩
      · exact Or.inr ⟨⟨hc, by omega⟩, hv⟩
  have h1 := card_union_of_disjoint hdisj
  rw [hun] at h1
  have h2 := card_free_C6_eq L b₁ c3 hb₁L hb₁4 hb3 hc3 hc6 v
  change (C6.filter fun c => v ∈ Fc L c3 c).card = (freeSmall L c3 v).card + bCount L c3 v at h1
  omega

lemma bCount_ge_one_of_d3p_le_one (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2)
    {v : Fin 13} (hd : d3 L v ≤ 1 + (if v ∈ b₁ then 1 else 0)) :
    1 ≤ bCount L c3 v := by
  rcases big_small_dichotomy L b₁ c3 hL3 hb₁L hb₁4 hb3 hc6 hbal with
    ⟨hB1, _, hB0⟩ | ⟨hB2, hS4, _⟩
  · obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (BIG L c3).card)
    refine card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, ?_⟩⟩
    simp only [Fc, mem_filter, mem_univ, true_and]
    intro A hA
    have hpos : 0 < (triplesOf L c3 c).card := card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
    have := hB0 c hc; omega
  · have hfs := card_freeSmall_eq L b₁ c3 hb₁L hb₁4 hb3 hc3 hc6 hbal v
    have hle : (freeSmall L c3 v).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
    omega

/-- Double-counting lower bounds on `∑ c ∈ C, (W ∩ Fc c).card` for `C ⊆ SMALL`. -/
lemma sum_inter_Fc_small_bounds (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (c3 : ↥(L3 L) → Fin 7)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (C : Finset (Fin 7)) (hCS : C ⊆ SMALL L c3) (W : Finset (Fin 13)) :
    C.card * (W.card - 6) ≤ ∑ c ∈ C, (W ∩ Fc L c3 c).card ∧
    (W ∩ b₁).card * (C.card - 2) + (W \ b₁).card * (C.card - 3) ≤
      ∑ c ∈ C, (W ∩ Fc L c3 c).card := by
  constructor
  · calc C.card * (W.card - 6)
        = ∑ _c ∈ C, (W.card - 6) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ C, (W ∩ Fc L c3 c).card := sum_le_sum fun c hc => by
          have hcS := hCS hc
          have hFc7 : (Fc L c3 c).card = 7 := by
            have h1 := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 (mem_filter.mp hcS).1
            have h2 := (mem_filter.mp hcS).2
            omega
          have hu := card_union_add_card_inter W (Fc L c3 c)
          have hle13 : (W ∪ Fc L c3 c).card ≤ 13 := (card_le_univ _).trans (by rw [Fintype.card_fin])
          omega
  · have hswap : ∑ c ∈ C, (W ∩ Fc L c3 c).card = ∑ w ∈ W, (C.filter fun c => w ∈ Fc L c3 c).card := by
      simp only [card_eq_sum_ones]
      calc ∑ c ∈ C, ∑ _w ∈ W ∩ Fc L c3 c, 1
          = ∑ c ∈ C, ∑ w ∈ W, if w ∈ Fc L c3 c then 1 else 0 :=
            sum_congr rfl fun c _ => by rw [← sum_filter]; exact sum_congr (by ext w; simp) (fun _ _ => rfl)
        _ = ∑ w ∈ W, ∑ c ∈ C, if w ∈ Fc L c3 c then 1 else 0 := Finset.sum_comm
        _ = ∑ w ∈ W, ∑ _c ∈ C.filter (fun c => w ∈ Fc L c3 c), 1 :=
            sum_congr rfl fun w _ => by rw [sum_filter]
    rw [hswap]
    have hpt : ∀ w ∈ W, C.card - (3 - (if w ∈ b₁ then 1 else 0)) ≤
        (C.filter fun c => w ∈ Fc L c3 c).card := fun w _ => by
      have hpart := card_filter_add_card_filter_not (s := C) (fun c => w ∈ Fc L c3 c)
      have hmiss : (C.filter fun c => w ∉ Fc L c3 c).card ≤ (C6.filter fun c => w ∉ Fc L c3 c).card :=
        card_le_card (filter_subset_filter _ (hCS.trans (filter_subset _ _)))
      have hC6_miss : (C6.filter fun c => w ∉ Fc L c3 c).card = d3 L w - (if w ∈ b₁ then 1 else 0) := by
        have h1 := card_free_C6_eq L b₁ c3 hb₁L hb₁4 hb3 hc3 hc6 w
        have h2 := card_filter_add_card_filter_not (s := C6) (fun c => w ∈ Fc L c3 c)
        rw [card_C6] at h2
        have h3 : (if w ∈ b₁ then 1 else 0) ≤ d3 L w := by
          by_cases hwb : w ∈ b₁
          · rw [if_pos hwb]
            exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hwb⟩⟩
          · rw [if_neg hwb]; omega
        omega
      have hd3 := hdeg w
      split_ifs at hC6_miss ⊢ <;> omega
    have hsplit : W = (W ∩ b₁) ∪ (W \ b₁) := by
      ext w; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hdisj : Disjoint (W ∩ b₁) (W \ b₁) :=
      disjoint_left.mpr fun w h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).2
    conv_rhs => rw [hsplit, sum_union hdisj]
    have h1 : (W ∩ b₁).card * (C.card - 2) ≤ ∑ w ∈ W ∩ b₁, (C.filter fun c => w ∈ Fc L c3 c).card := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun w hw => ?_
      have h := hpt w (mem_inter.mp hw).1
      rw [if_pos (mem_inter.mp hw).2] at h; exact h
    have h2 : (W \ b₁).card * (C.card - 3) ≤ ∑ w ∈ W \ b₁, (C.filter fun c => w ∈ Fc L c3 c).card := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun w hw => ?_
      have h := hpt w (mem_sdiff.mp hw).1
      rw [if_neg (mem_sdiff.mp hw).2] at h; exact h
    omega

/-- Equality-case killer (Op 4'): kills the unique `LHS = RHS = 6` equality case in `exists_small_cover`. -/
lemma small_eq6_kill (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (need' : Fin 13 → ℕ)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 (SMALL L c3) N)
    (hopt_s : ∀ N', ValidOn L c3 (SMALL L c3) N' → scoreOn (Dset L) need' N' ≤ scoreOn (Dset L) need' N)
    {u z₁ : Fin 13} (huD : u ∈ Dset L) (hu_lt : degN N u < need' u)
    (hz₁De : z₁ ∈ (Dset L).erase u) (hz₁_nb1 : z₁ ∉ b₁) (hz₁_d3 : d3 L z₁ = 1)
    (hz₁_deg3 : degN N z₁ = 3) (hz₁_need3 : need' z₁ = 3)
    (Uu : Finset (Fin 7)) (hUu_sub : Uu ⊆ SMALL L c3) (hUu3 : Uu.card = 3)
    (hUu_u : ∀ c ∈ Uu, u ∈ Fc L c3 c ∧ ¬ matchedIn (N c) u)
    (hUu_z₁ : ∀ c ∈ Uu, matchedIn (N c) z₁)
    (hRu_z₁ : ∀ c ∈ Uu, ∃ w, ({z₁, w} : Finset (Fin 13)) ∈ N c ∧ w ∈ N2 L u)
    (hcstar_ex : ∃ cstar ∈ freeSmall L c3 z₁, cstar ∉ Uu)
    (hcstar_noD : ∀ cstar ∈ SMALL L c3, cstar ∉ Uu → ∀ z ∈ (Dset L).erase u,
      degN N z ≤ need' z → ¬ matchedIn (N cstar) z)
    (hXB_le1 : ((N2 L u).filter fun w => ∃ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∈ N c').card ≤ 1) :
    False := by
  let D := Dset L
  obtain ⟨cstar, hcstar_fs, hcstar_notU⟩ := hcstar_ex
  have hcstarS : cstar ∈ SMALL L c3 := (mem_filter.mp hcstar_fs).1
  have hz₁Fcstar : z₁ ∈ Fc L c3 cstar := (mem_filter.mp hcstar_fs).2
  have hz₁u : z₁ ≠ u := (mem_erase.mp hz₁De).1
  have hz₁D : z₁ ∈ D := (mem_erase.mp hz₁De).2
  have hz₁_unm_star : ¬ matchedIn (N cstar) z₁ :=
    hcstar_noD cstar hcstarS hcstar_notU z₁ hz₁De (by omega)
  -- For each c ∈ Uu, z₁ has a unique partner p(c) ∈ N2 u; the 3 partners p(c) are pairwise distinct!
  choose! p hp using hRu_z₁
  have hp_inj : Set.InjOn p (Uu : Set (Fin 7)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    by_contra hne
    exact disjoint_left.mp (hVN.pdisj c₁ c₂ hne) (hp c₁ hc₁).1 (heq ▸ (hp c₂ hc₂).1)
  have hP3 : (Uu.image p).card = 3 := by rw [card_image_of_injOn hp_inj, hUu3]
  -- At most 1 of the 3 partners p(c) can be matched to u in some N c' (since hXB_le1)!
  -- So there exists c₁ ∈ Uu such that w₁ := p c₁ has ∀ c', {u, w₁} ∉ N c'!
  let UsedU_N := (N2 L u).filter fun w => ∃ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∈ N c'
  have hex_c₁ : ∃ c₁ ∈ Uu, p c₁ ∉ UsedU_N := by
    by_contra hall
    push Not at hall
    have hsub : Uu.image p ⊆ UsedU_N := image_subset_iff.mpr hall
    have hc := card_le_card hsub
    change UsedU_N.card ≤ 1 at hXB_le1
    omega
  obtain ⟨c₁, hc₁U, hw₁_free⟩ := hex_c₁
  let w₁ := p c₁
  have hc₁S : c₁ ∈ SMALL L c3 := hUu_sub hc₁U
  have hc1star : c₁ ≠ cstar := fun h => hcstar_notU (h ▸ hc₁U)
  have hz₁w₁ : ({z₁, w₁} : Finset (Fin 13)) ∈ N c₁ := (hp c₁ hc₁U).1
  have hw₁N2u : w₁ ∈ N2 L u := (hp c₁ hc₁U).2
  have hw₁u : w₁ ≠ u := mem_N2_ne L hw₁N2u
  have hw₁z₁ : w₁ ≠ z₁ := fun h => by
    have hc := (mem_filter.mp ((hVN.matchAt c₁).sub hz₁w₁)).2; rw [h] at hc; simp at hc
  have huFc₁ : u ∈ Fc L c3 c₁ := (hUu_u c₁ hc₁U).1
  have hu_unm₁ : ¬ matchedIn (N c₁) u := (hUu_u c₁ hc₁U).2
  have hw₁Fc₁ : w₁ ∈ Fc L c3 c₁ := (hVN.matchAt c₁).inFc _ hz₁w₁ (mem_insert_of_mem (mem_singleton_self _))
  have huw₁_free : ∀ c' : Fin 7, ({u, w₁} : Finset (Fin 13)) ∉ N c' := fun c' hc' =>
    hw₁_free (mem_filter.mpr ⟨hw₁N2u, ⟨c', hc'⟩⟩)
  -- The remaining 2 colors in Uu.erase c₁ give the 2 other partners of z₁ in N!
  -- Also z₁ is ONLY matched in Uu (since degN N z₁ = 3 = Uu.card and z₁ is matched in all of Uu)!
  have hz₁_only_Uu : ∀ c' : Fin 7, matchedIn (N c') z₁ → c' ∈ Uu := by
    have hsub : Uu ⊆ univ.filter fun c' : Fin 7 => matchedIn (N c') z₁ := fun c hc =>
      mem_filter.mpr ⟨mem_univ _, hUu_z₁ c hc⟩
    have heq : Uu = univ.filter fun c' : Fin 7 => matchedIn (N c') z₁ :=
      eq_of_subset_of_card_le hsub (by change degN N z₁ ≤ Uu.card; omega)
    intro c' hc'
    rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hc'⟩
  -- Pick y ∈ (N2 z₁ ∩ Fc cstar) \ ((Uu.erase c₁).image p ∪ (if matchedIn (N cstar) u then {partner_star(u)} else ∅))!
  let Forb1 := (Uu.erase c₁).image p
  let Forb2 := univ.filter fun x : Fin 13 => ({u, x} : Finset (Fin 13)) ∈ N cstar
  have hF1_le2 : Forb1.card ≤ 2 := (card_image_le).trans (by rw [card_erase_of_mem hc₁U, hUu3])
  have hF2_le1 : Forb2.card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb =>
      partner_unique (hVN.matchAt cstar) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hN2z₁_ge4 : 4 ≤ (N2 L z₁ ∩ Fc L c3 cstar).card := by
    have h1 := card_N2_inter_Fc_ge L c3 z₁ cstar
    have h2 := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 z₁
    have hFc7 : (Fc L c3 cstar).card = 7 := by
      have ha := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 (mem_filter.mp hcstarS).1
      have hb := (mem_filter.mp hcstarS).2; omega
    rw [if_neg hz₁_nb1, hz₁_d3] at h2; omega
  have hy_pos : 0 < ((N2 L z₁ ∩ Fc L c3 cstar) \ (Forb1 ∪ Forb2)).card := by
    have h1 := card_sdiff_add_card_inter (N2 L z₁ ∩ Fc L c3 cstar) (Forb1 ∪ Forb2)
    have h2 : ((N2 L z₁ ∩ Fc L c3 cstar) ∩ (Forb1 ∪ Forb2)).card ≤ (Forb1 ∪ Forb2).card :=
      card_le_card inter_subset_right
    have h3 := card_union_le Forb1 Forb2
    omega
  obtain ⟨y, hy⟩ := card_pos.mp hy_pos
  have hyN2 : y ∈ N2 L z₁ := (mem_inter.mp (mem_sdiff.mp hy).1).1
  have hyFcstar : y ∈ Fc L c3 cstar := (mem_inter.mp (mem_sdiff.mp hy).1).2
  have hy_notF1 : y ∉ Forb1 := fun h => (mem_sdiff.mp hy).2 (mem_union_left _ h)
  have hy_notF2 : y ∉ Forb2 := fun h => (mem_sdiff.mp hy).2 (mem_union_right _ h)
  have hyz₁ : y ≠ z₁ := mem_N2_ne L hyN2
  -- Key: {z₁, y} ∉ N c' for ALL c' ≠ c₁! (And if c' = c₁, we are ERASING {z₁, w₁} from N c₁!)
  have hz₁y_free : ∀ c' : Fin 7, c' ≠ c₁ → ({z₁, y} : Finset (Fin 13)) ∉ N c' := fun c' hc' hmem => by
    have hc'U : c' ∈ Uu := hz₁_only_Uu c' ⟨{z₁, y}, hmem, mem_insert_self _ _⟩
    have hyp : y = p c' := partner_unique (hVN.matchAt c') hmem (hp c' hc'U).1
    exact hy_notF1 (mem_image.mpr ⟨c', mem_erase.mpr ⟨hc', hc'U⟩, hyp.symm⟩)
  have hne_z1y_uw1 : ({z₁, y} : Finset (Fin 13)) ≠ {u, w₁} := fun h => by
    have hm : z₁ ∈ ({u, w₁} : Finset (Fin 13)) := h ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at hm
    exact hm.elim hz₁u hw₁z₁.symm
  -- Now construct M₁ = insert {u, w₁} ((N c₁).erase {z₁, w₁}), and M* = insert {z₁, y} (if y matched to q in N cstar then erase {y, q} else N cstar)!
  let M₁ := insert ({u, w₁} : Finset (Fin 13)) ((N c₁).erase {z₁, w₁})
  have hM₁ : IsMatch L c3 c₁ M₁ := isMatch_insert (isMatch_erase (hVN.matchAt c₁) _)
    (mem_filter.mp hw₁N2u).2 huFc₁ hw₁Fc₁
    (by rw [matchedIn_erase_pair (hVN.matchAt c₁) hz₁w₁ u]; intro h; exact hu_unm₁ h.1)
    (by rw [matchedIn_erase_pair (hVN.matchAt c₁) hz₁w₁ w₁]; intro h; exact h.2.2 rfl)
  by_cases hym : matchedIn (N cstar) y
  · obtain ⟨q, hqy, hyq⟩ := partner_of_matched (hVN.matchAt cstar) hym
    -- Note: q ≠ z₁ (since z₁ is unmatched in N cstar), and q ∉ CritOther (by hcstar_noD)!
    -- Wait: what if q = u?! That means {u, y} ∈ N cstar, which means y ∈ Forb2 — IMPOSSIBLE since hy_notF2!
    have hqu : q ≠ u := fun h => hy_notF2 (mem_filter.mpr ⟨mem_univ _, by rw [pair_comm, ← h]; exact hyq⟩)
    have hqz₁ : q ≠ z₁ := fun h => hz₁_unm_star ⟨{y, q}, hyq, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hq_notCrit : ¬ isCrit D need' N q := fun ⟨hqD, hqle⟩ =>
      hcstar_noD cstar hcstarS hcstar_notU q (mem_erase.mpr ⟨hqu, hqD⟩) hqle
        ⟨{y, q}, hyq, mem_insert_of_mem (mem_singleton_self _)⟩
    let Mstar := insert ({z₁, y} : Finset (Fin 13)) ((N cstar).erase {y, q})
    let N' := Function.update (Function.update N c₁ M₁) cstar Mstar
    have hMstar : IsMatch L c3 cstar Mstar := isMatch_insert (isMatch_erase (hVN.matchAt cstar) _)
      (mem_filter.mp hyN2).2 hz₁Fcstar hyFcstar
      (by rw [matchedIn_erase_pair (hVN.matchAt cstar) hyq z₁]; intro h; exact hz₁_unm_star h.1)
      (by rw [matchedIn_erase_pair (hVN.matchAt cstar) hyq y]; intro h; exact h.2.1 rfl)
    have hM12 : Disjoint M₁ Mstar := disjoint_left.mpr fun e he1 he2 => by
      rcases mem_insert.mp he1 with rfl | he1' <;> rcases mem_insert.mp he2 with h' | he2'
      · exact hne_z1y_uw1 h'.symm
      · exact huw₁_free cstar (mem_erase.mp he2').2
      · rw [h'] at he1'
        exact (mem_erase.mp he1').1 (by
          have h1 : y = w₁ := partner_unique (hVN.matchAt c₁) (mem_erase.mp he1').2 hz₁w₁
          rw [h1])
      · exact disjoint_left.mp (hVN.pdisj c₁ cstar hc1star) (mem_erase.mp he1').2 (mem_erase.mp he2').2
    have hV' : ValidOn L c3 (SMALL L c3) N' := validOn_update2_direct hVN hc₁S hcstarS hc1star hM₁ hMstar hM12
      (fun c' hc'1 hc'2 => disjoint_left.mpr fun e he1 heN => by
        rcases mem_insert.mp he1 with rfl | he1'
        · exact huw₁_free c' heN
        · exact disjoint_left.mp (hVN.pdisj c₁ c' hc'1.symm) (mem_erase.mp he1').2 heN)
      (fun c' hc'1 hc'2 => disjoint_left.mpr fun e he2 heN => by
        rcases mem_insert.mp he2 with rfl | he2'
        · exact hz₁y_free c' hc'1 heN
        · exact disjoint_left.mp (hVN.pdisj cstar c' hc'2.symm) (mem_erase.mp he2').2 heN)
    have hlt : scoreOn D need' N < scoreOn D need' N' := by
      refine scoreOn_strict_of_pointwise D need' N N' u huD hu_lt ?_ ?_
      · have hd : degN N' u + (if matchedIn (N c₁) u then 1 else 0) + (if matchedIn (N cstar) u then 1 else 0) =
            degN N u + (if matchedIn M₁ u then 1 else 0) + (if matchedIn Mstar u then 1 else 0) :=
          degN_update2 N hc1star M₁ Mstar u
        have hm1 : matchedIn M₁ u := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
        by_cases hyu : y = u
        · subst y
          have hm2 : matchedIn Mstar u := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
          rw [if_neg hu_unm₁, if_pos hym, if_pos hm1, if_pos hm2] at hd; omega
        · have h2 : matchedIn (N cstar) u → matchedIn Mstar u := fun h =>
            (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_erase_pair (hVN.matchAt cstar) hyq u).mpr ⟨h, fun he => hyu he.symm, fun he => hqu he.symm⟩))
          by_cases hus : matchedIn (N cstar) u
          · rw [if_neg hu_unm₁, if_pos hus, if_pos hm1, if_pos (h2 hus)] at hd; omega
          · rw [if_neg hu_unm₁, if_neg hus, if_pos hm1] at hd; split_ifs at hd <;> omega
      · intro v hvD hvu
        have hd : degN N' v + (if matchedIn (N c₁) v then 1 else 0) + (if matchedIn (N cstar) v then 1 else 0) =
            degN N v + (if matchedIn M₁ v then 1 else 0) + (if matchedIn Mstar v then 1 else 0) :=
          degN_update2 N hc1star M₁ Mstar v
        by_cases hvq : v = q
        · subst hvq
          have hgt : need' v < degN N v := by by_contra hle; exact hq_notCrit ⟨hvD, by omega⟩
          have h1 : matchedIn (N c₁) v → matchedIn M₁ v := fun h => by
            by_cases hvw₁ : v = w₁
            · subst hvw₁; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
            · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_erase_pair (hVN.matchAt c₁) hz₁w₁ v).mpr ⟨h, hqz₁, hvw₁⟩))
          by_cases ha : matchedIn (N c₁) v
          · rw [if_pos ha, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
          · rw [if_neg ha] at hd; split_ifs at hd <;> omega
        · by_cases hvz₁ : v = z₁
          · subst hvz₁
            have ha : matchedIn (N c₁) v := ⟨{v, w₁}, hz₁w₁, mem_insert_self _ _⟩
            have hm2 : matchedIn Mstar v := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
            rw [if_pos ha, if_neg hz₁_unm_star, if_pos hm2] at hd; split_ifs at hd <;> omega
          · have h1 : matchedIn (N c₁) v → matchedIn M₁ v := fun h => by
              by_cases hvw₁ : v = w₁
              · subst hvw₁; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
              · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_erase_pair (hVN.matchAt c₁) hz₁w₁ v).mpr ⟨h, hvz₁, hvw₁⟩))
            have h2 : matchedIn (N cstar) v → matchedIn Mstar v := fun h => by
              by_cases hvy : v = y
              · subst hvy; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
              · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_erase_pair (hVN.matchAt cstar) hyq v).mpr ⟨h, hvy, hvq⟩))
            by_cases ha : matchedIn (N c₁) v <;> by_cases hb : matchedIn (N cstar) v
            · rw [if_pos ha, if_pos hb, if_pos (h1 ha), if_pos (h2 hb)] at hd; omega
            · rw [if_pos ha, if_neg hb, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_pos hb, if_pos (h2 hb)] at hd; split_ifs at hd <;> omega
            · rw [if_neg ha, if_neg hb] at hd; split_ifs at hd <;> omega
    have hle := hopt_s N' hV'
    change scoreOn D need' N' ≤ scoreOn D need' N at hle
    omega
  · -- y is UNMATCHED in N cstar: even simpler! Mstar = insert {z₁, y} (N cstar)!
    let Mstar := insert ({z₁, y} : Finset (Fin 13)) (N cstar)
    let N' := Function.update (Function.update N c₁ M₁) cstar Mstar
    have hMstar : IsMatch L c3 cstar Mstar := isMatch_insert (hVN.matchAt cstar)
      (mem_filter.mp hyN2).2 hz₁Fcstar hyFcstar hz₁_unm_star hym
    have hM12 : Disjoint M₁ Mstar := disjoint_left.mpr fun e he1 he2 => by
      rcases mem_insert.mp he1 with rfl | he1' <;> rcases mem_insert.mp he2 with h' | he2'
      · exact hne_z1y_uw1 h'.symm
      · exact huw₁_free cstar he2'
      · rw [h'] at he1'
        exact (mem_erase.mp he1').1 (by
          have h1 : y = w₁ := partner_unique (hVN.matchAt c₁) (mem_erase.mp he1').2 hz₁w₁
          rw [h1])
      · exact disjoint_left.mp (hVN.pdisj c₁ cstar hc1star) (mem_erase.mp he1').2 he2'
    have hV' : ValidOn L c3 (SMALL L c3) N' := validOn_update2_direct hVN hc₁S hcstarS hc1star hM₁ hMstar hM12
      (fun c' hc'1 hc'2 => disjoint_left.mpr fun e he1 heN => by
        rcases mem_insert.mp he1 with rfl | he1'
        · exact huw₁_free c' heN
        · exact disjoint_left.mp (hVN.pdisj c₁ c' hc'1.symm) (mem_erase.mp he1').2 heN)
      (fun c' hc'1 hc'2 => disjoint_left.mpr fun e he2 heN => by
        rcases mem_insert.mp he2 with rfl | he2'
        · exact hz₁y_free c' hc'1 heN
        · exact disjoint_left.mp (hVN.pdisj cstar c' hc'2.symm) he2' heN)
    have hlt : scoreOn D need' N < scoreOn D need' N' := by
      refine scoreOn_strict_of_pointwise D need' N N' u huD hu_lt ?_ ?_
      · have hd : degN N' u + (if matchedIn (N c₁) u then 1 else 0) + (if matchedIn (N cstar) u then 1 else 0) =
            degN N u + (if matchedIn M₁ u then 1 else 0) + (if matchedIn Mstar u then 1 else 0) :=
          degN_update2 N hc1star M₁ Mstar u
        have hm1 : matchedIn M₁ u := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
        have h2 : matchedIn (N cstar) u → matchedIn Mstar u := fun h => (matchedIn_insert_pair _ _ _ _).mpr (Or.inl h)
        by_cases hus : matchedIn (N cstar) u
        · rw [if_neg hu_unm₁, if_pos hus, if_pos hm1, if_pos (h2 hus)] at hd; omega
        · rw [if_neg hu_unm₁, if_neg hus, if_pos hm1] at hd; split_ifs at hd <;> omega
      · intro v _ _
        have hd : degN N' v + (if matchedIn (N c₁) v then 1 else 0) + (if matchedIn (N cstar) v then 1 else 0) =
            degN N v + (if matchedIn M₁ v then 1 else 0) + (if matchedIn Mstar v then 1 else 0) :=
          degN_update2 N hc1star M₁ Mstar v
        by_cases hvz₁ : v = z₁
        · subst hvz₁
          have ha : matchedIn (N c₁) v := ⟨{v, w₁}, hz₁w₁, mem_insert_self _ _⟩
          have hm2 : matchedIn Mstar v := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
          rw [if_pos ha, if_neg hz₁_unm_star, if_pos hm2] at hd; split_ifs at hd <;> omega
        · have h1 : matchedIn (N c₁) v → matchedIn M₁ v := fun h => by
            by_cases hvw₁ : v = w₁
            · subst hvw₁; exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
            · exact (matchedIn_insert_pair _ _ _ _).mpr (Or.inl ((matchedIn_erase_pair (hVN.matchAt c₁) hz₁w₁ v).mpr ⟨h, hvz₁, hvw₁⟩))
          have h2 : matchedIn (N cstar) v → matchedIn Mstar v := fun h => (matchedIn_insert_pair _ _ _ _).mpr (Or.inl h)
          by_cases ha : matchedIn (N c₁) v <;> by_cases hb : matchedIn (N cstar) v
          · rw [if_pos ha, if_pos hb, if_pos (h1 ha), if_pos (h2 hb)] at hd; omega
          · rw [if_pos ha, if_neg hb, if_pos (h1 ha)] at hd; split_ifs at hd <;> omega
          · rw [if_neg ha, if_pos hb, if_pos (h2 hb)] at hd; split_ifs at hd <;> omega
          · rw [if_neg ha, if_neg hb] at hd; split_ifs at hd <;> omega
    have hle := hopt_s N' hV'
    change scoreOn D need' N' ≤ scoreOn D need' N at hle
    omega

/-- Fact 2 helper for `exists_small_cover`: Op 3 recoloring bound on `Gu \ Uu`. -/
lemma small_cover_Gu_inj (L : Finset (Finset (Fin 13))) (c3 : ↥(L3 L) → Fin 7)
    (need' : Fin 13 → ℕ)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 (SMALL L c3) N)
    (hopt_s : ∀ N', ValidOn L c3 (SMALL L c3) N' → scoreOn (Dset L) need' N' ≤ scoreOn (Dset L) need' N)
    {u : Fin 13} (huD' : u ∈ Dset L) (hu_lt : degN N u < need' u) :
    let D := Dset L
    let FSu := freeSmall L c3 u
    let Uu := FSu.filter fun c => ¬ matchedIn (N c) u
    let UsedU := FSu.filter fun c => matchedIn (N c) u
    let CritOther := (D.erase u).filter fun z => degN N z ≤ need' z
    let Gu := Uu ∪ UsedU.filter fun c' =>
      ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ ∃ c ∈ Uu, x ∈ Fc L c3 c ∧ ¬ matchedIn (N c) x
    let Ru := (N2 L u).filter fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c'
    ∀ c' ∈ Gu \ Uu, (Ru ∩ Fc L c3 c').card ≤ (CritOther.filter (matchedIn (N c'))).card := by
  intro D FSu Uu UsedU CritOther Gu Ru
  have hGu_sdiff : Gu \ Uu ⊆ UsedU := fun c hc => by
    have hm := (mem_sdiff.mp hc).1; have hn := (mem_sdiff.mp hc).2
    rcases mem_union.mp hm with h | h
    · exact (hn h).elim
    · exact (mem_filter.mp h).1
  intro c' hc'
  have hc'Used : c' ∈ UsedU := hGu_sdiff hc'
  have hc'S : c' ∈ SMALL L c3 := (mem_filter.mp (mem_filter.mp hc'Used).1).1
  have huFc' : u ∈ Fc L c3 c' := (mem_filter.mp (mem_filter.mp hc'Used).1).2
  have hrec : ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ ∃ c ∈ Uu, x ∈ Fc L c3 c ∧ ¬ matchedIn (N c) x := by
    rcases mem_union.mp (mem_sdiff.mp hc').1 with h | h
    · exact ((mem_sdiff.mp hc').2 h).elim
    · exact (mem_filter.mp h).2
  obtain ⟨x, hux, c, hcU, hxFc, hx_unm⟩ := hrec
  have hcS : c ∈ SMALL L c3 := (mem_filter.mp (mem_filter.mp hcU).1).1
  have huFc : u ∈ Fc L c3 c := (mem_filter.mp (mem_filter.mp hcU).1).2
  have hu_unm : ¬ matchedIn (N c) u := (mem_filter.mp hcU).2
  have hcc' : c ≠ c' := fun h => hu_unm ⟨{u, x}, h ▸ hux, mem_insert_self _ _⟩
  -- Build N₁ by moving {u, x} from N c' to N c! Every vertex has IDENTICAL degN!
  let M₁ := insert ({u, x} : Finset (Fin 13)) (N c)
  let M₂ := (N c').erase {u, x}
  let N₁ := Function.update (Function.update N c M₁) c' M₂
  have hM₁ : IsMatch L c3 c M₁ := isMatch_insert (hVN.matchAt c) ((hVN.matchAt c').sub hux) huFc hxFc hu_unm hx_unm
  have hM₂ : IsMatch L c3 c' M₂ := isMatch_erase (hVN.matchAt c') _
  have hM12 : Disjoint M₁ M₂ := disjoint_left.mpr fun e h1 h2 => by
    rcases mem_insert.mp h1 with rfl | h1'
    · exact (mem_erase.mp h2).1 rfl
    · exact disjoint_left.mp (hVN.pdisj c c' hcc') h1' (mem_erase.mp h2).2
  have hVN₁ : ValidOn L c3 (SMALL L c3) N₁ := validOn_update2_direct hVN hcS hc'S hcc' hM₁ hM₂ hM12
    (fun c'' hc''1 hc''2 => disjoint_left.mpr fun e h1 heN => by
      rcases mem_insert.mp h1 with rfl | h1'
      · exact disjoint_left.mp (hVN.pdisj c' c'' hc''2.symm) hux heN
      · exact disjoint_left.mp (hVN.pdisj c c'' hc''1.symm) h1' heN)
    (fun c'' hc''1 hc''2 => disjoint_of_subset_left (erase_subset _ _) (hVN.pdisj c' c'' hc''2.symm))
  have hdeg_eq : ∀ v : Fin 13, degN N₁ v = degN N v := fun v => by
    have hd : degN N₁ v + (if matchedIn (N c) v then 1 else 0) + (if matchedIn (N c') v then 1 else 0) =
        degN N v + (if matchedIn M₁ v then 1 else 0) + (if matchedIn M₂ v then 1 else 0) :=
      degN_update2 N hcc' M₁ M₂ v
    by_cases hvu : v = u
    · subst hvu
      have hm1 : matchedIn M₁ v := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inl rfl))
      have hm2 : ¬ matchedIn M₂ v := by rw [matchedIn_erase_pair (hVN.matchAt c') hux v]; intro h; exact h.2.1 rfl
      have hm' : matchedIn (N c') v := ⟨{v, x}, hux, mem_insert_self _ _⟩
      rw [if_neg hu_unm, if_pos hm', if_pos hm1, if_neg hm2] at hd; omega
    · by_cases hvx : v = x
      · subst hvx
        have hm1 : matchedIn M₁ v := (matchedIn_insert_pair _ _ _ _).mpr (Or.inr (Or.inr rfl))
        have hm2 : ¬ matchedIn M₂ v := by rw [matchedIn_erase_pair (hVN.matchAt c') hux v]; intro h; exact h.2.2 rfl
        have hm' : matchedIn (N c') v := ⟨{u, v}, hux, mem_insert_of_mem (mem_singleton_self _)⟩
        rw [if_neg hx_unm, if_pos hm', if_pos hm1, if_neg hm2] at hd; omega
      · have h1 : matchedIn M₁ v ↔ matchedIn (N c) v := by
          rw [matchedIn_insert_pair]
          exact ⟨fun h => h.resolve_right (fun hr => by rcases hr with rfl | rfl; exact hvu rfl; exact hvx rfl), Or.inl⟩
        have h2 : matchedIn M₂ v ↔ matchedIn (N c') v := by
          rw [matchedIn_erase_pair (hVN.matchAt c') hux v]; exact ⟨fun h => h.1, fun h => ⟨h, hvu, hvx⟩⟩
        by_cases ha : matchedIn (N c) v <;> by_cases hb : matchedIn (N c') v
        · rw [if_pos ha, if_pos hb, if_pos (h1.mpr ha), if_pos (h2.mpr hb)] at hd; omega
        · rw [if_pos ha, if_neg hb, if_pos (h1.mpr ha), if_neg (mt h2.mp hb)] at hd; omega
        · rw [if_neg ha, if_pos hb, if_neg (mt h1.mp ha), if_pos (h2.mpr hb)] at hd; omega
        · rw [if_neg ha, if_neg hb, if_neg (mt h1.mp ha), if_neg (mt h2.mp hb)] at hd; omega
  have hscore_eq : scoreOn D need' N₁ = scoreOn D need' N :=
    sum_congr rfl fun v _ => by rw [hdeg_eq v]
  have hopt_N₁ : ∀ N', ValidOn L c3 (SMALL L c3) N' → (∀ a ∈ SMALL L c3, a ≠ c' → N' a = N₁ a) →
      scoreOn D need' N' ≤ scoreOn D need' N₁ := fun N' hV' _ => hscore_eq.symm ▸ hopt_s N' hV'
  have hN₁c' : N₁ c' = M₂ := by dsimp only [N₁]; exact Function.update_self c' M₂ (Function.update N c M₁)
  have hN₁c : N₁ c = M₁ := by
    dsimp only [N₁]; rw [Function.update_of_ne hcc', Function.update_self]
  have hu_unm₁ : ¬ matchedIn (N₁ c') u := by
    rw [hN₁c']
    rw [matchedIn_erase_pair (hVN.matchAt c') hux u]; intro h; exact h.2.1 rfl
  have hex : ∀ w ∈ Ru ∩ Fc L c3 c', ∃ z ∈ CritOther, ({w, z} : Finset (Fin 13)) ∈ N c' := by
    intro w hw
    have hwN2 := (mem_filter.mp (mem_inter.mp hw).1).1
    have hw_freeN := (mem_filter.mp (mem_inter.mp hw).1).2
    have hwFc' := (mem_inter.mp hw).2
    have hw_free₁ : ∀ c'' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N₁ c'' := fun c'' hc'' => by
      by_cases h2 : c'' = c'
      · subst h2; rw [hN₁c'] at hc''
        exact hw_freeN c'' (mem_erase.mp hc'').2
      · dsimp only [N₁] at hc''; rw [Function.update_of_ne h2] at hc''
        by_cases h1 : c'' = c
        · subst h1; rw [Function.update_self] at hc''
          rcases mem_insert.mp hc'' with heq | heN
          · exact hw_freeN c' (heq ▸ hux)
          · exact hw_freeN c'' heN
        · rw [Function.update_of_ne h1] at hc''; exact hw_freeN c'' hc''
    obtain ⟨z, hzu, _, hwz, hzcrit⟩ := op12_matched_crit hVN₁ hc'S hopt_N₁ huD' (by rw [hdeg_eq u]; exact hu_lt)
      huFc' hu_unm₁ hwN2 hwFc' hw_free₁
    rw [hN₁c'] at hwz
    exact ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hzu, hzcrit.1⟩, by rw [← hdeg_eq z]; exact hzcrit.2⟩, (mem_erase.mp hwz).2⟩
  choose! f hf using hex
  refine card_le_card_of_injOn f (fun w hw => mem_filter.mpr
    ⟨(hf w hw).1, ⟨{w, f w}, (hf w hw).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩) ?_
  intro w₁ hw₁ w₂ hw₂ heq
  exact partner_unique (hVN.matchAt c') (by rw [pair_comm]; exact (hf w₁ hw₁).2)
    (by rw [pair_comm, heq]; exact (hf w₂ hw₂).2)

/-- Fact 3 helper for `exists_small_cover`: `b1c` boost on `Uu`. -/
lemma small_cover_b1c_boost (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2)
    (s : Fin 13)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 (SMALL L c3) N)
    (hopt_c : ∀ c : Fin 7, ∀ N', ValidOn L c3 (SMALL L c3) N' →
      (∀ c' ∈ SMALL L c3, c' ≠ c → N' c' = N c') →
      scoreOn (Dset L) (fun v => if v ∈ Dset L then (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v else 0) N' ≤
      scoreOn (Dset L) (fun v => if v ∈ Dset L then (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v else 0) N)
    {u : Fin 13} (huD' : u ∈ Dset L)
    (hu_lt : degN N u < (if u ∈ Dset L then (2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0)) - bCount L c3 u else 0))
    (h_Uu_match :
      let D := Dset L
      let need' : Fin 13 → ℕ := fun v => if v ∈ D then (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v else 0
      let FSu := freeSmall L c3 u
      let Uu := FSu.filter fun c => ¬ matchedIn (N c) u
      let UsedU := FSu.filter fun c => matchedIn (N c) u
      let CritOther := (D.erase u).filter fun z => degN N z ≤ need' z
      let Gu := Uu ∪ UsedU.filter fun c' =>
        ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ ∃ c ∈ Uu, x ∈ Fc L c3 c ∧ ¬ matchedIn (N c) x
      let Bu := FSu \ Gu
      let Bu0 := Bu.filter fun c' => ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ x ∉ CritOther
      let Ru := (N2 L u).filter fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c'
      let XB0 := univ.filter fun x : Fin 13 => ∃ c' ∈ Bu0, ({u, x} : Finset (Fin 13)) ∈ N c'
      ∀ c ∈ Uu, ∀ v ∈ (Ru ∪ XB0) ∩ Fc L c3 c, ∃ z ∈ CritOther, ({v, z} : Finset (Fin 13)) ∈ N c)
    (h_Uu_inj :
      let D := Dset L
      let need' : Fin 13 → ℕ := fun v => if v ∈ D then (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v else 0
      let FSu := freeSmall L c3 u
      let Uu := FSu.filter fun c => ¬ matchedIn (N c) u
      let UsedU := FSu.filter fun c => matchedIn (N c) u
      let CritOther := (D.erase u).filter fun z => degN N z ≤ need' z
      let Gu := Uu ∪ UsedU.filter fun c' =>
        ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ ∃ c ∈ Uu, x ∈ Fc L c3 c ∧ ¬ matchedIn (N c) x
      let Bu := FSu \ Gu
      let Bu0 := Bu.filter fun c' => ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ x ∉ CritOther
      let Ru := (N2 L u).filter fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c'
      let XB0 := univ.filter fun x : Fin 13 => ∃ c' ∈ Bu0, ({u, x} : Finset (Fin 13)) ∈ N c'
      ∀ c ∈ Uu, ((Ru ∪ XB0) ∩ Fc L c3 c).card ≤ (CritOther.filter (matchedIn (N c))).card) :
    let D := Dset L
    let need' : Fin 13 → ℕ := fun v => if v ∈ D then (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v else 0
    let FSu := freeSmall L c3 u
    let Uu := FSu.filter fun c => ¬ matchedIn (N c) u
    let UsedU := FSu.filter fun c => matchedIn (N c) u
    let CritOther := (D.erase u).filter fun z => degN N z ≤ need' z
    let Gu := Uu ∪ UsedU.filter fun c' =>
      ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ ∃ c ∈ Uu, x ∈ Fc L c3 c ∧ ¬ matchedIn (N c) x
    let Bu := FSu \ Gu
    let Bu1 := Bu.filter fun c' => ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ x ∈ CritOther
    Bu1.card = 1 → bCount L c3 u = 0 → degN N u = 1 → Uu.card = 3 → Gu.card = 3 →
      ∀ c ∈ Uu, 2 ≤ (CritOther.filter (matchedIn (N c))).card := by
  intro D need' FSu Uu UsedU CritOther Gu Bu Bu1
  let Bu0 := Bu.filter fun c' => ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ x ∉ CritOther
  let Ru := (N2 L u).filter fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c'
  let XB0 := univ.filter fun x : Fin 13 => ∃ c' ∈ Bu0, ({u, x} : Finset (Fin 13)) ∈ N c'
  have hBu_sub_Used : Bu ⊆ UsedU := fun c hc => by
    have hF := (mem_sdiff.mp hc).1; have hnG := (mem_sdiff.mp hc).2
    have hnm : matchedIn (N c) u := by by_contra h; exact hnG (subset_union_left (mem_filter.mpr ⟨hF, h⟩))
    exact mem_filter.mpr ⟨hF, hnm⟩
  intro hB1c hb0u hk1 hU3 hG3 c hcU
  have hcS : c ∈ SMALL L c3 := (mem_filter.mp (mem_filter.mp hcU).1).1
  have huFc : u ∈ Fc L c3 c := (mem_filter.mp (mem_filter.mp hcU).1).2
  have hu_unm : ¬ matchedIn (N c) u := (mem_filter.mp hcU).2
  have hFc7 : (Fc L c3 c).card = 7 := by
    have ha := card_Fc_eq L b₁ c3 hb₁4 hb3 hc3 hc6 (mem_filter.mp hcS).1
    have hb := (mem_filter.mp hcS).2; omega
  obtain ⟨c', hc'B1⟩ := card_eq_one.mp hB1c
  have hc'mem : c' ∈ Bu1 := by rw [hc'B1]; exact mem_singleton_self c'
  obtain ⟨x, hux, hxCrit⟩ := (mem_filter.mp hc'mem).2
  have hxDe : x ∈ D.erase u := (mem_filter.mp hxCrit).1
  have hxu : x ≠ u := (mem_erase.mp hxDe).1
  have hxD : x ∈ D := (mem_erase.mp hxDe).2
  have hxle : degN N x ≤ need' x := (mem_filter.mp hxCrit).2
  -- Note: u ∉ b₁ (since bCount u = 0, while v ∈ b₁ ⇒ bCount v ≥ 1!) and d3 u = 2!
  have hu_nb1 : u ∉ b₁ := fun h => by
    have h1 := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
      (v := u) (by rw [if_pos h]; exact (mem_filter.mp huD').2)
    omega
  have hu_d3 : d3 L u = 2 := by
    have h2 := (mem_filter.mp huD').2
    by_contra hne
    have h1 := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
      (v := u) (by rw [if_neg hu_nb1]; omega)
    omega
  -- Since degN N u = 1 and {u, x} ∈ N c', N2 u \ Ru = {x}!
  have hN2u_sub : N2 L u ⊆ insert x Ru := fun w hw => by
    by_cases hwx : w = x
    · exact hwx ▸ mem_insert_self _ _
    · refine mem_insert_of_mem (mem_filter.mpr ⟨hw, fun c'' hc'' => ?_⟩)
      have hcc'' : c'' = c' := by
        have hm1 : c' ∈ univ.filter fun a : Fin 7 => matchedIn (N a) u :=
          mem_filter.mpr ⟨mem_univ _, ⟨{u, x}, hux, mem_insert_self _ _⟩⟩
        have hm2 : c'' ∈ univ.filter fun a : Fin 7 => matchedIn (N a) u :=
          mem_filter.mpr ⟨mem_univ _, ⟨{u, w}, hc'', mem_insert_self _ _⟩⟩
        have hle1 : (univ.filter fun a : Fin 7 => matchedIn (N a) u).card ≤ 1 := by
          change degN N u ≤ 1; omega
        exact card_le_one.mp hle1 c'' hm2 c' hm1
      exact hwx (partner_unique (hVN.matchAt c') (hcc'' ▸ hc'') hux)
  have hN2u_Fc_ge2 : 2 ≤ (N2 L u ∩ Fc L c3 c).card := by
    have h1 := card_N2_inter_Fc_ge L c3 u c
    have h2 := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 u
    rw [if_neg hu_nb1, hu_d3] at h2; omega
  by_cases hxFc : x ∈ Fc L c3 c
  · -- x ∈ Fc c, and c' ∈ Bu ⇒ x IS matched in N c (say to w)!
    have hc'notG : c' ∉ Gu := (mem_sdiff.mp (mem_filter.mp hc'mem).1).2
    have hxm : matchedIn (N c) x := by
      by_contra hnot
      exact hc'notG (mem_union_right _ (mem_filter.mpr ⟨hBu_sub_Used (mem_filter.mp hc'mem).1, x, hux, c, hcU, hxFc, hnot⟩))
    obtain ⟨w, hwx, hxw⟩ := partner_of_matched (hVN.matchAt c) hxm
    -- Since x ∈ CritOther and x is matched in N c, we already have x ∈ CritOther.filter (matchedIn (N c))!
    -- We just need ONE MORE vertex q ∈ (CritOther.filter (matchedIn (N c))).erase x!
    have hx_in : x ∈ CritOther.filter (matchedIn (N c)) := mem_filter.mpr ⟨hxCrit, hxm⟩
    -- Look at Ru ∩ Fc c: card ≥ 2 - 1 = 1!
    have hRuFc_ge1 : 1 ≤ (Ru ∩ Fc L c3 c).card := by
      have hsub : N2 L u ∩ Fc L c3 c ⊆ insert x (Ru ∩ Fc L c3 c) := fun v hv => by
        rcases mem_insert.mp (hN2u_sub (mem_inter.mp hv).1) with rfl | hvR
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hvR, (mem_inter.mp hv).2⟩)
      have h1 := card_le_card hsub
      have h2 := card_insert_le x (Ru ∩ Fc L c3 c)
      omega
    by_cases hwR : w ∈ Ru ∩ Fc L c3 c
    · -- Case: {w, x} ∈ N c with w ∈ Ru ∩ Fc c! Use op34_matched_crit on x!
      -- First check |availN x c| ≥ 1!
      -- Remember bCount x ≥ 1 (since bCount u = 0 and |{v | bCount v = 0}| ≤ 1)!
      have hbx_ge1 : 1 ≤ bCount L c3 x := by
        by_contra h0
        have hsub : ({u, x} : Finset (Fin 13)) ⊆ univ.filter fun v : Fin 13 => bCount L c3 v = 0 :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hb0u⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by omega⟩))
        have h1 := (card_le_card hsub).trans (card_bCount_zero_le_one L b₁ c3 hlin hL3 hb₁L hb₁4 hb3 hc6 hbal)
        rw [card_pair hxu.symm] at h1; omega
      -- Check degN N x ≥ 2 (matched in c' AND in c, with c ≠ c' since c ∈ Uu, c' ∈ Bu)!
      have hcc' : c ≠ c' := fun h => hu_unm ⟨{u, x}, h ▸ hux, mem_insert_self _ _⟩
      have hdegx_ge2 : 2 ≤ degN N x := by
        have hsub : ({c, c'} : Finset (Fin 7)) ⊆ univ.filter fun a : Fin 7 => matchedIn (N a) x :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, hxm⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, ⟨{u, x}, hux, mem_insert_of_mem (mem_singleton_self _)⟩⟩))
        have h1 := card_le_card hsub
        rw [card_pair hcc'] at h1; exact h1
      -- Therefore need' x ≥ 2! Check that |availN x c| ≥ 1!
      have hRx_ge1 : 1 ≤ (availN L c3 N c x).card := by
        have h1 := card_availN_ge hVN c x
        have h2 := card_N2_inter_Fc_ge L c3 x c
        have h3 := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 x
        have hneedx : need' x = (2 * defV L x - (if x = s ∧ x ∈ b₁ then 1 else 0)) - bCount L c3 x := if_pos hxD
        have hxd3 := hdeg x
        have hx2 := (mem_filter.mp hxD).2
        -- If x ∈ b₁ ∧ x ≠ s ∧ bCount x = 1: then d3 x = 2 ⇒ defV x = 1 ⇒ need' x = 2 - 1 = 1 < 2 ≤ degN N x, impossible!
        -- Wait: if x ∈ b₁ ∧ defV x = 2 (d3 x = 1): then d3p x = 0 ⇒ bCount x = BIG.card = 2 (Pat B since bCount u = 0)!
        -- YES!! Let's check Pat B (BIG.card = 2) because bCount u = 0 rules out Pat A!
        have hB2 : (BIG L c3).card = 2 := by
          rcases big_small_dichotomy L b₁ c3 hL3 hb₁L hb₁4 hb3 hc6 hbal with ⟨hB1, _, hB0⟩ | ⟨hB2, _, _⟩
          · exfalso
            obtain ⟨cb, hcb⟩ := card_pos.mp (by omega : 0 < (BIG L c3).card)
            have huFcb : u ∈ Fc L c3 cb := by
              simp only [Fc, mem_filter, mem_univ, true_and]
              intro A hA
              have hp : 0 < (triplesOf L c3 cb).card := card_pos.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, hA⟩⟩
              have := hB0 cb hcb; omega
            have hp : 0 < bCount L c3 u := card_pos.mpr ⟨cb, mem_filter.mpr ⟨hcb, huFcb⟩⟩
            omega
          · exact hB2
        have hbx_if_b1d1 : x ∈ b₁ → d3 L x = 1 → bCount L c3 x = 2 := fun hxb hxd1 => by
          have hfs := card_freeSmall_eq L b₁ c3 hb₁L hb₁4 hb3 hc3 hc6 hbal x
          have hS4 : (SMALL L c3).card = 4 := by
            rcases big_small_dichotomy L b₁ c3 hL3 hb₁L hb₁4 hb3 hc6 hbal with ⟨hB1, _, _⟩ | ⟨_, hS4, _⟩
            · omega
            · exact hS4
          have hfs_le : (freeSmall L c3 x).card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
          have hbx_le : bCount L c3 x ≤ 2 := (card_le_card (filter_subset _ _)).trans (by omega)
          rw [if_pos hxb, hxd1] at hfs; omega
        by_cases hxb : x ∈ b₁
        · have hxd1_ge : 1 ≤ d3 L x := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hxb⟩⟩
          by_cases hxs : x = s
          · rw [if_pos hxb] at h3; rw [if_pos ⟨hxs, hxb⟩] at hneedx; dsimp [defV] at hneedx; omega
          · rw [if_pos hxb] at h3; rw [if_neg (fun h => hxs h.1)] at hneedx; dsimp [defV] at hneedx
            by_cases hxd1 : d3 L x = 1
            · have := hbx_if_b1d1 hxb hxd1; omega
            · omega
        · rw [if_neg hxb] at h3; rw [if_neg (fun h => hxb h.2)] at hneedx; dsimp [defV] at hneedx; omega
      obtain ⟨y, hy⟩ := card_pos.mp hRx_ge1
      have hyN2 := (mem_inter.mp (mem_filter.mp hy).1).1
      have hyFc := (mem_inter.mp (mem_filter.mp hy).1).2
      have hy_free := (mem_filter.mp hy).2
      have hyu : y ≠ u := fun h => hy_free c' (by rw [h, pair_comm]; exact hux)
      have hyw : y ≠ w := fun h => hy_free c (h ▸ hxw)
      obtain ⟨q, hqu, hqx, _, _, hyq, hqcrit⟩ := op34_matched_crit hVN hcS (hopt_c c) huD' hu_lt
        huFc hu_unm (mem_filter.mp (mem_inter.mp hwR).1).1 (mem_inter.mp hwR).2
        (mem_filter.mp (mem_inter.mp hwR).1).2 (by rw [pair_comm]; exact hxw)
        hyN2 hyFc hyu hyw hy_free
      have hq_in : q ∈ CritOther.filter (matchedIn (N c)) := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hqu, hqcrit.1⟩, hqcrit.2⟩,
         ⟨{y, q}, hyq, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      have hsub2 : ({x, q} : Finset (Fin 13)) ⊆ CritOther.filter (matchedIn (N c)) :=
        insert_subset hx_in (singleton_subset_iff.mpr hq_in)
      have hc2 := card_le_card hsub2
      rw [card_pair hqx.symm] at hc2; exact hc2
    · -- Case: w ∉ Ru ∩ Fc c! Pick ANY v ∈ Ru ∩ Fc c: its partner z ∈ CritOther in N c satisfies z ≠ x (else v = w)!
      obtain ⟨v, hv⟩ := card_pos.mp hRuFc_ge1
      obtain ⟨z, hzCrit, hvz⟩ := h_Uu_match c hcU v (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩)
      have hzx : z ≠ x := fun h => by
        have hvw : v = w := partner_unique (hVN.matchAt c) (by rw [pair_comm, ← h]; exact hvz) hxw
        exact hwR (hvw ▸ hv)
      have hz_in : z ∈ CritOther.filter (matchedIn (N c)) :=
        mem_filter.mpr ⟨hzCrit, ⟨{v, z}, hvz, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      have hsub2 : ({x, z} : Finset (Fin 13)) ⊆ CritOther.filter (matchedIn (N c)) :=
        insert_subset hx_in (singleton_subset_iff.mpr hz_in)
      have hc2 := card_le_card hsub2
      rw [card_pair hzx.symm] at hc2; exact hc2
  · -- x ∉ Fc c: then N2 u ∩ Fc c ⊆ Ru ∩ Fc c (card ≥ 2)!
    have hsub : N2 L u ∩ Fc L c3 c ⊆ (Ru ∪ XB0) ∩ Fc L c3 c := fun v hv => by
      rcases mem_insert.mp (hN2u_sub (mem_inter.mp hv).1) with rfl | hvR
      · exact (hxFc (mem_inter.mp hv).2).elim
      · exact mem_inter.mpr ⟨mem_union_left _ hvR, (mem_inter.mp hv).2⟩
    exact hN2u_Fc_ge2.trans ((card_le_card hsub).trans (h_Uu_inj c hcU))

/-- Equality-case wrapper helper for `exists_small_cover` Subcase 3B (`LHS = RHS = 6`). -/
lemma small_cover_eq6_case (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L)
    (need' : Fin 13 → ℕ)
    (hneed'_def : ∀ v ∈ Dset L, need' v = (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v)
    {N : Fin 7 → Finset (Finset (Fin 13))} (hVN : ValidOn L c3 (SMALL L c3) N)
    (hopt_s : ∀ N', ValidOn L c3 (SMALL L c3) N' → scoreOn (Dset L) need' N' ≤ scoreOn (Dset L) need' N)
    {u : Fin 13} (huD' : u ∈ Dset L) (hub1 : u ∉ b₁) (hu_lt : degN N u < need' u)
    (hdef1 : defV L u = 1)
    (hDe_ge2 : 2 ≤ ((Dset L).erase u).card)
    (hsum_def_other : ∑ z ∈ (Dset L).erase u, defV L z = 5 - defV L u)
    (hneed'_le_b1 : ∀ z ∈ Dset L, 1 ≤ bCount L c3 z → need' z + 1 ≤ 2 * defV L z)
    (hneed'_le_0 : ∀ z ∈ Dset L, need' z ≤ 2 * defV L z)
    (hsum_need'_bound :
      ∑ z ∈ (Dset L).erase u, need' z + ((Dset L).erase u).card + (if s ∈ b₁ ∧ s ∈ (Dset L).erase u then 1 else 0) ≤
      2 * (5 - defV L u) + (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card)
    (hb0_other_le : (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card ≤
      (if bCount L c3 u = 0 then 0 else 1))
    (Uu Gu Bu1 : Finset (Fin 7))
    (Ru XB0 XB1 CritOther : Finset (Fin 13))
    (LHS RHS : ℕ)
    (hUu_sub_Gu : Uu ⊆ Gu)
    (hUu_sub_S : Uu ⊆ SMALL L c3)
    (hUu_u : ∀ c ∈ Uu, u ∈ Fc L c3 c ∧ ¬ matchedIn (N c) u)
    (hRu_eq : Ru = (N2 L u).filter fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c')
    (hRu_sub_N2 : Ru ⊆ N2 L u)
    (hRu_card : Ru.card + degN N u = (N2 L u).card)
    (hXB0_sub_N2 : XB0 ⊆ N2 L u)
    (hXB1_card : XB1.card = Bu1.card)
    (hCrit_sub : CritOther ⊆ (Dset L).erase u)
    (hCrit_le : ∀ z ∈ CritOther, degN N z ≤ need' z)
    (hCrit_mem : ∀ z ∈ (Dset L).erase u, degN N z ≤ need' z → z ∈ CritOther)
    (hLHS_def : LHS = ∑ c ∈ Uu, ((Ru ∪ XB0) ∩ Fc L c3 c).card + ∑ c ∈ Gu \ Uu, (Ru ∩ Fc L c3 c).card)
    (hRHS_def : RHS = ∑ c ∈ Gu, (CritOther.filter (matchedIn (N c))).card)
    (h_Uu_match : ∀ c ∈ Uu, ∀ v ∈ (Ru ∪ XB0) ∩ Fc L c3 c, ∃ z ∈ CritOther, ({v, z} : Finset (Fin 13)) ∈ N c)
    (h_Uu_inj : ∀ c ∈ Uu, ((Ru ∪ XB0) ∩ Fc L c3 c).card ≤ (CritOther.filter (matchedIn (N c))).card)
    (hLHS_le_RHS : LHS ≤ RHS)
    (hRHS_swap : RHS = ∑ z ∈ CritOther, (Gu.filter fun c => matchedIn (N c) z).card)
    (hRHS_pt : ∀ z ∈ CritOther, (Gu.filter fun c => matchedIn (N c) z).card ≤ min (need' z - (if z ∈ XB1 then 1 else 0)) Gu.card)
    (hRHS_le : RHS ≤ ∑ z ∈ CritOther, min (need' z - (if z ∈ XB1 then 1 else 0)) Gu.card)
    (hRHS_le_sum : RHS + XB1.card ≤ ∑ z ∈ (Dset L).erase u, need' z) :
    Uu.card = 3 → Gu.card = 3 → Bu1.card = 0 → degN N u ≤ 1 → 6 ≤ LHS → False := by
  intro hU3 hG3 hB1c0 hdeg_le1 hLHS6
  -- First prove: if b₁ ∩ Dset L is nonempty, then RHS ≤ 5 < 6!
  have hb1D_empty : b₁ ∩ Dset L = ∅ := by
    by_contra hne
    have hne' : (b₁ ∩ Dset L).Nonempty := nonempty_iff_ne_empty.mpr hne
    have hs_mem := hs_inD hne'
    have hs_b1 : s ∈ b₁ := (mem_inter.mp hs_mem).1
    have hsu : s ≠ u := fun h => hub1 (h ▸ hs_b1)
    have hsDe : s ∈ b₁ ∧ s ∈ (Dset L).erase u := ⟨hs_b1, mem_erase.mpr ⟨hsu, (mem_inter.mp hs_mem).2⟩⟩
    rw [if_pos hsDe] at hsum_need'_bound
    by_cases hDe3 : 3 ≤ ((Dset L).erase u).card
    · have : (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card ≤ 1 := by
        split_ifs at hb0_other_le <;> omega
      omega
    · have hDe2 : ((Dset L).erase u).card = 2 := by omega
      obtain ⟨z₁, z₂, hz12, hDe_pair⟩ := card_eq_two.mp hDe2
      have hz1De : z₁ ∈ (Dset L).erase u := by rw [hDe_pair]; simp
      have hz2De : z₂ ∈ (Dset L).erase u := by rw [hDe_pair]; simp
      rw [hDe_pair, sum_pair hz12] at hsum_def_other
      have hd1_ge : 1 ≤ defV L z₁ := by have := (mem_filter.mp (mem_erase.mp hz1De).2).2; dsimp [defV]; omega
      have hd2_ge : 1 ≤ defV L z₂ := by have := (mem_filter.mp (mem_erase.mp hz2De).2).2; dsimp [defV]; omega
      have hRHS_pair : RHS ≤ min (need' z₁) 3 + min (need' z₂) 3 := by
        have hsub : CritOther ⊆ {z₁, z₂} := hDe_pair ▸ hCrit_sub
        have h1 := sum_le_sum_of_subset (f := fun z => min (need' z) 3) hsub
        have h2 : ∑ z ∈ CritOther, min (need' z - (if z ∈ XB1 then 1 else 0)) Gu.card ≤
            ∑ z ∈ CritOther, min (need' z) 3 := sum_le_sum fun z _ => by rw [hG3]; omega
        rw [sum_pair hz12] at h1; omega
      by_cases h22 : defV L z₁ = 2 ∧ defV L z₂ = 2
      · -- Both defV = 2 ⇒ both have bCount ≥ 1 ⇒ other_b0 = 0!
        have hb0_0 : (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro z hz
          have hzD := (mem_erase.mp (mem_filter.mp hz).1).2
          have hz0 := (mem_filter.mp hz).2
          have hz_in : z = z₁ ∨ z = z₂ := by
            have hm := (mem_filter.mp hz).1; rw [hDe_pair] at hm; simp only [mem_insert, mem_singleton] at hm; exact hm
          have hzd1 : d3 L z = 1 := by rcases hz_in with rfl | rfl <;> dsimp [defV] at h22 <;> omega
          have := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal (v := z) (by omega)
          omega
        omega
      · -- Partition is (3, 1) or (1, 3): min (need' 3) 3 ≤ 3 and need' 1 ≤ 2 ⇒ RHS ≤ 5!
        have h1 := hneed'_le_0 z₁ (mem_erase.mp hz1De).2
        have h2 := hneed'_le_0 z₂ (mem_erase.mp hz2De).2
        omega
  -- Now b₁ ∩ Dset L = ∅! Prove RHS ≤ 6 AND extract z₁ ∈ (Dset L).erase u with defV z₁ = 2 ∧ need' z₁ = 3 ∧ ∑_{z ∈ (Dset L).erase u} need' z = 6!
  have hb0_le1 : (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card ≤ 1 := by
    split_ifs at hb0_other_le <;> omega
  have hno_def3 : ∀ z ∈ (Dset L).erase u, defV L z ≤ 2 := by
    intro z hz
    by_contra hgt
    have hle3 : defV L z ≤ 3 := by dsimp [defV]; omega
    have hdz3 : defV L z = 3 := by omega
    -- Remaining ((Dset L).erase u).erase z has sum def = 1 ⇒ card = 1, single z₂ with defV z₂ = 1!
    have hrem_sum : ∑ w ∈ ((Dset L).erase u).erase z, defV L w = 1 := by
      rw [← add_sum_erase _ _ hz] at hsum_def_other; omega
    have hrem1 : (((Dset L).erase u).erase z).card = 1 := by
      have hle : (((Dset L).erase u).erase z).card ≤ 1 := by
        have ha : (((Dset L).erase u).erase z).card = ∑ _w ∈ ((Dset L).erase u).erase z, 1 := by simp
        have hb : ∑ _w ∈ ((Dset L).erase u).erase z, 1 ≤ ∑ w ∈ ((Dset L).erase u).erase z, defV L w :=
          sum_le_sum fun w hw => by have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hw).2).2).2; dsimp [defV]; omega
        omega
      have hpos : 0 < (((Dset L).erase u).erase z).card := by rw [card_erase_of_mem hz]; omega
      omega
    obtain ⟨z₂, hz₂_eq⟩ := card_eq_one.mp hrem1
    have hz₂De : z₂ ∈ (Dset L).erase u := (mem_erase.mp (by rw [hz₂_eq]; exact mem_singleton_self z₂ : z₂ ∈ ((Dset L).erase u).erase z)).2
    have hz12 : z ≠ z₂ := (mem_erase.mp (by rw [hz₂_eq]; exact mem_singleton_self z₂ : z₂ ∈ ((Dset L).erase u).erase z)).1.symm
    have hDe_pair : (Dset L).erase u = {z, z₂} := by
      rw [← insert_erase hz, hz₂_eq]
    have hdz2 : defV L z₂ = 1 := by rw [hz₂_eq, sum_singleton] at hrem_sum; exact hrem_sum
    have hRHS5 : RHS ≤ 5 := by
      have hsub : CritOther ⊆ {z, z₂} := hDe_pair ▸ hCrit_sub
      have h1 := sum_le_sum_of_subset (f := fun w => min (need' w) 3) hsub
      have h2 : ∑ w ∈ CritOther, min (need' w - (if w ∈ XB1 then 1 else 0)) Gu.card ≤
          ∑ w ∈ CritOther, min (need' w) 3 := sum_le_sum fun w _ => by rw [hG3]; omega
      rw [sum_pair hz12] at h1
      have hnz2 := hneed'_le_0 z₂ (mem_erase.mp hz₂De).2
      omega
    omega
  -- Therefore ∃ z₁ ∈ (Dset L).erase u with defV z₁ = 2 (else all defV = 1 ⇒ |(Dset L).erase u| = 4 ⇒ ∑ need' ≤ 8 - 4 + 1 = 5 < 6)!
  have hex_z₁ : ∃ z₁ ∈ (Dset L).erase u, defV L z₁ = 2 ∧ need' z₁ = 3 := by
    have hex2 : ∃ z₁ ∈ (Dset L).erase u, defV L z₁ = 2 := by
      by_contra hall1
      push Not at hall1
      have hsum_eq : ∑ z ∈ (Dset L).erase u, defV L z = ((Dset L).erase u).card := by
        calc ∑ z ∈ (Dset L).erase u, defV L z = ∑ _z ∈ (Dset L).erase u, 1 := sum_congr rfl fun z hz => by
              have h1 := hno_def3 z hz; have h2 := hall1 z hz
              have h3 := (mem_filter.mp (mem_erase.mp hz).2).2; dsimp [defV] at h1 h2 ⊢; omega
          _ = ((Dset L).erase u).card := by simp
      omega
    obtain ⟨z₁, hz₁De, hz₁def2⟩ := hex2
    have hz₁d3 : d3 L z₁ = 1 := by dsimp [defV] at hz₁def2; omega
    have hbz₁ : 1 ≤ bCount L c3 z₁ := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal (v := z₁) (by omega)
    have hnz₁_le3 := hneed'_le_b1 z₁ (mem_erase.mp hz₁De).2 hbz₁
    by_cases hnz₁3 : need' z₁ = 3
    · exact ⟨z₁, hz₁De, hz₁def2, hnz₁3⟩
    · -- If need' z₁ ≤ 2: then remaining ((Dset L).erase u).erase z₁ has sum def = 2,
      -- so ∑_{z ≠ z₁} need' z ≤ 3 (either 1 vertex of def 2 with need' ≤ 3, or 2 vertices of def 1 with ≤ 1 having bCount=0 ⇒ need' ≤ 3)!
      -- Wait: if 1 vertex z₂ of def 2 with need' z₂ = 3, then z₂ satisfies the goal!
      -- Otherwise ∑_{z ≠ z₁} need' z ≤ 3 (wait: if need' z₁ ≤ 2 and ∑_{z ≠ z₁} need' z ≤ 3, then ∑ need' ≤ 5 < 6!)
      have hrem_sum : ∑ z ∈ ((Dset L).erase u).erase z₁, defV L z = 2 := by
        rw [← add_sum_erase _ _ hz₁De] at hsum_def_other; omega
      have hrem_card : (((Dset L).erase u).erase z₁).card = 1 ∨ (((Dset L).erase u).erase z₁).card = 2 := by
        have hle2 : (((Dset L).erase u).erase z₁).card ≤ 2 := by
          have ha : (((Dset L).erase u).erase z₁).card = ∑ _z ∈ ((Dset L).erase u).erase z₁, 1 := by simp
          have hb : ∑ _z ∈ ((Dset L).erase u).erase z₁, 1 ≤ ∑ z ∈ ((Dset L).erase u).erase z₁, defV L z :=
            sum_le_sum fun z hz => by have := (mem_filter.mp (mem_erase.mp (mem_erase.mp hz).2).2).2; dsimp [defV]; omega
          omega
        have hpos : 1 ≤ (((Dset L).erase u).erase z₁).card := by rw [card_erase_of_mem hz₁De]; omega
        omega
      rcases hrem_card with h1 | h2
      · obtain ⟨z₂, hz₂_eq⟩ := card_eq_one.mp h1
        have hz₂De : z₂ ∈ (Dset L).erase u := (mem_erase.mp (by rw [hz₂_eq]; exact mem_singleton_self z₂ : z₂ ∈ ((Dset L).erase u).erase z₁)).2
        have hz₂def2 : defV L z₂ = 2 := by rw [hz₂_eq, sum_singleton] at hrem_sum; exact hrem_sum
        have hbz₂ : 1 ≤ bCount L c3 z₂ := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
          (by dsimp [defV] at hz₂def2; omega)
        have hnz₂_le3 := hneed'_le_b1 z₂ (mem_erase.mp hz₂De).2 hbz₂
        have hsum_eq : ∑ z ∈ (Dset L).erase u, need' z = need' z₁ + need' z₂ := by
          rw [← add_sum_erase _ _ hz₁De, hz₂_eq, sum_singleton]
        omega
      · -- |((Dset L).erase u).erase z₁| = 2 ⇒ ((Dset L).erase u).card = 3!
        -- Then ∑ need' z ≤ 8 - 3 + 1 = 6; wait: need' z₁ ≤ 2, and remaining 2 vertices have def = 1,
        -- at most 1 of them has bCount = 0, so their need' sum is ≤ 2 + 1 = 3 ⇒ total ≤ 5 < 6!
        have hrem_need : ∑ z ∈ ((Dset L).erase u).erase z₁, need' z ≤ 3 := by
          obtain ⟨a, b, hab, hab_eq⟩ := card_eq_two.mp h2
          have haDe : a ∈ (Dset L).erase u := (mem_erase.mp (by rw [hab_eq]; simp : a ∈ ((Dset L).erase u).erase z₁)).2
          have hbDe : b ∈ (Dset L).erase u := (mem_erase.mp (by rw [hab_eq]; simp : b ∈ ((Dset L).erase u).erase z₁)).2
          rw [hab_eq, sum_pair hab] at hrem_sum ⊢
          have hda : 1 ≤ defV L a := by have := (mem_filter.mp (mem_erase.mp haDe).2).2; dsimp [defV]; omega
          have hdb : 1 ≤ defV L b := by have := (mem_filter.mp (mem_erase.mp hbDe).2).2; dsimp [defV]; omega
          by_cases ha0 : bCount L c3 a = 0
          · have hb1 : 1 ≤ bCount L c3 b := by
              by_contra h0
              have hsub : ({a, b} : Finset (Fin 13)) ⊆ univ.filter fun v : Fin 13 => bCount L c3 v = 0 :=
                insert_subset (mem_filter.mpr ⟨mem_univ _, ha0⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, by omega⟩))
              have hc := (card_le_card hsub).trans (card_bCount_zero_le_one L b₁ c3 hlin hL3 hb₁L hb₁4 hb3 hc6 hbal)
              rw [card_pair hab] at hc; omega
            have := hneed'_le_0 a (mem_erase.mp haDe).2
            have := hneed'_le_b1 b (mem_erase.mp hbDe).2 hb1
            omega
          · have := hneed'_le_b1 a (mem_erase.mp haDe).2 (by omega)
            have := hneed'_le_0 b (mem_erase.mp hbDe).2
            omega
        rw [← add_sum_erase _ _ hz₁De] at hRHS_le_sum
        omega
  obtain ⟨z₁, hz₁De, hz₁def2, hz₁need3⟩ := hex_z₁
  have hz₁D : z₁ ∈ Dset L := (mem_erase.mp hz₁De).2
  have hz₁d3 : d3 L z₁ = 1 := by dsimp [defV] at hz₁def2; omega
  have hz₁_nb1 : z₁ ∉ b₁ := fun h => by
    have hm : z₁ ∈ b₁ ∩ Dset L := mem_inter.mpr ⟨h, hz₁D⟩; rw [hb1D_empty] at hm; simp at hm
  -- Prove ∑ z ∈ (Dset L).erase u, need' z = 6 (in fact ≤ 6, hence = 6 = RHS = LHS)!
  have hsum_need_le6 : ∑ z ∈ (Dset L).erase u, need' z ≤ 6 := by
    have hDe_cases : ((Dset L).erase u).card = 2 ∨ 3 ≤ ((Dset L).erase u).card := by omega
    rcases hDe_cases with h2 | h3
    · -- |(Dset L).erase u| = 2 ⇒ both vertices have defV = 2 ⇒ other_b0 = 0 ⇒ ∑ need' ≤ 8 - 2 + 0 = 6!
      obtain ⟨a, b, hab, hab_eq⟩ := card_eq_two.mp h2
      have haDe : a ∈ (Dset L).erase u := by rw [hab_eq]; simp
      have hbDe : b ∈ (Dset L).erase u := by rw [hab_eq]; simp
      have ha2 := hno_def3 a haDe; have hb2 := hno_def3 b hbDe
      rw [hab_eq, sum_pair hab] at hsum_def_other ⊢
      have hba := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
        (v := a) (by dsimp [defV] at ha2 hb2 hsum_def_other hdef1; omega)
      have hbb := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
        (v := b) (by dsimp [defV] at ha2 hb2 hsum_def_other hdef1; omega)
      have := hneed'_le_b1 a (mem_erase.mp haDe).2 hba
      have := hneed'_le_b1 b (mem_erase.mp hbDe).2 hbb
      omega
    · -- |(Dset L).erase u| ≥ 3 ⇒ ∑ need' ≤ 8 - 3 + 1 = 6!
      omega
  have hRHS6 : RHS = 6 := by omega
  have hsum_need_eq6 : ∑ z ∈ (Dset L).erase u, need' z = 6 := by omega
  -- Since RHS = ∑_{z ∈ CritOther} (Gu.filter (matchedIn (N ·) z)).card = 6 = ∑_{z ∈ (Dset L).erase u} need' z,
  -- AND Gu = Uu (since Uu ⊆ Gu and both have card 3!):
  --   1. CritOther = (Dset L).erase u (every z ∈ (Dset L).erase u has degN N z = need' z and ALL its edges lie in Uu!)
  --   2. In every c ∈ Uu, ((Ru ∪ XB0) ∩ Fc c).card = (CritOther.filter (matchedIn (N c))).card (bijection!),
  --      so z₁'s partner in N c lies in Ru ∪ XB0 ⊆ N2 u!
  --   3. freeSmall z₁ has card 4 (since need' z₁ = 3 ⇒ bCount z₁ = 1, d3 z₁ = 1, z₁ ∉ b₁ ⇒ freeSmall z₁ = 4!),
  --      so ∃ cstar ∈ freeSmall z₁, cstar ∉ Uu!
  have hGu_eq_Uu : Gu = Uu := (eq_of_subset_of_card_le hUu_sub_Gu (by omega)).symm
  have hXB1_0 : XB1 = ∅ := card_eq_zero.mp (by omega)
  have hCrit_eq : ∀ z ∈ (Dset L).erase u,
      (if z ∈ CritOther then (Uu.filter fun c => matchedIn (N c) z).card else 0) = need' z := by
    have hsum_eq : ∑ z ∈ (Dset L).erase u, (if z ∈ CritOther then (Uu.filter fun c => matchedIn (N c) z).card else 0) =
        ∑ z ∈ (Dset L).erase u, need' z := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hCrit_sub]
      rw [← hGu_eq_Uu, ← hRHS_swap, hRHS6, hsum_need_eq6]
    have hle_pt : ∀ z ∈ (Dset L).erase u,
        (if z ∈ CritOther then (Uu.filter fun c => matchedIn (N c) z).card else 0) ≤ need' z := fun z _ => by
      by_cases hzC : z ∈ CritOther
      · rw [if_pos hzC]
        have h1 := hRHS_pt z hzC
        rw [hGu_eq_Uu, hXB1_0] at h1; simp only [notMem_empty, ite_false, Nat.sub_zero] at h1
        exact le_trans h1 (min_le_left _ _)
      · rw [if_neg hzC]; omega
    intro z hz
    by_contra hne
    have hlt_z : (if z ∈ CritOther then (Uu.filter fun c => matchedIn (N c) z).card else 0) < need' z :=
      lt_of_le_of_ne (hle_pt z hz) hne
    have hlt_s := sum_lt_sum hle_pt ⟨z, hz, hlt_z⟩
    omega
  have hz₁_Crit : z₁ ∈ CritOther := by
    have he := hCrit_eq z₁ hz₁De
    by_contra hn; rw [if_neg hn] at he; omega
  have hz₁_U3 : (Uu.filter fun c => matchedIn (N c) z₁).card = 3 := by
    have he := hCrit_eq z₁ hz₁De; rw [if_pos hz₁_Crit] at he; omega
  have hz₁_deg3 : degN N z₁ = 3 := by
    have hle := hCrit_le z₁ hz₁_Crit
    have hge : (Uu.filter fun c => matchedIn (N c) z₁).card ≤ degN N z₁ :=
      card_le_card fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
    omega
  have hUu_z₁ : ∀ c ∈ Uu, matchedIn (N c) z₁ := by
    have heq : Uu.filter (fun c => matchedIn (N c) z₁) = Uu :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro c hc; rw [← heq] at hc; exact (mem_filter.mp hc).2
  have hUu_bij : ∀ c ∈ Uu, ((Ru ∪ XB0) ∩ Fc L c3 c).card = (CritOther.filter (matchedIn (N c))).card := by
    intro c hc
    by_contra hne
    have hlt_c : ((Ru ∪ XB0) ∩ Fc L c3 c).card < (CritOther.filter (matchedIn (N c))).card :=
      lt_of_le_of_ne (h_Uu_inj c hc) hne
    have hlt_s := sum_lt_sum h_Uu_inj ⟨c, hc, hlt_c⟩
    have hLHS_eq : LHS = ∑ c ∈ Uu, ((Ru ∪ XB0) ∩ Fc L c3 c).card := by
      rw [hLHS_def, hGu_eq_Uu, sdiff_self, bot_eq_empty, sum_empty, add_zero]
    have hRHS_eq : RHS = ∑ c ∈ Uu, (CritOther.filter (matchedIn (N c))).card := by
      rw [hRHS_def, hGu_eq_Uu]
    omega
  have hRu_z₁ : ∀ c ∈ Uu, ∃ w, ({z₁, w} : Finset (Fin 13)) ∈ N c ∧ w ∈ N2 L u := by
    intro c hc
    choose! f hf using h_Uu_match c hc
    have himg : ((Ru ∪ XB0) ∩ Fc L c3 c).image f = CritOther.filter (matchedIn (N c)) := by
      refine eq_of_subset_of_card_le (image_subset_iff.mpr fun v hv => mem_filter.mpr
        ⟨(hf v hv).1, ⟨{v, f v}, (hf v hv).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩) ?_
      rw [card_image_of_injOn]
      · rw [hUu_bij c hc]
      · intro v₁ hv₁ v₂ hv₂ heq
        exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hf v₁ hv₁).2)
          (by rw [pair_comm, heq]; exact (hf v₂ hv₂).2)
    have hz₁_in : z₁ ∈ CritOther.filter (matchedIn (N c)) :=
      mem_filter.mpr ⟨hz₁_Crit, hUu_z₁ c hc⟩
    rw [← himg, mem_image] at hz₁_in
    obtain ⟨w, hw, hfw⟩ := hz₁_in
    refine ⟨w, by rw [pair_comm, ← hfw]; exact (hf w hw).2, ?_⟩
    rcases mem_union.mp (mem_inter.mp hw).1 with hR | hX
    · exact hRu_sub_N2 hR
    · exact hXB0_sub_N2 hX
  have hcstar_ex : ∃ cstar ∈ freeSmall L c3 z₁, cstar ∉ Uu := by
    have hbz₁ : bCount L c3 z₁ = 1 := by
      have hge := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal (v := z₁) (by omega)
      have hnz : need' z₁ = (2 * defV L z₁ - (if z₁ = s ∧ z₁ ∈ b₁ then 1 else 0)) - bCount L c3 z₁ := hneed'_def z₁ hz₁D
      rw [if_neg (fun h => hz₁_nb1 h.2), hz₁def2] at hnz; omega
    have hfs4 : (freeSmall L c3 z₁).card = 4 := by
      have h := card_freeSmall_eq L b₁ c3 hb₁L hb₁4 hb3 hc3 hc6 hbal z₁
      rw [if_neg hz₁_nb1, hz₁d3, hbz₁] at h; omega
    have hpos : 0 < (freeSmall L c3 z₁ \ Uu).card := by
      have h1 := card_sdiff_add_card_inter (freeSmall L c3 z₁) Uu
      have h2 : (freeSmall L c3 z₁ ∩ Uu).card ≤ Uu.card := card_le_card inter_subset_right
      omega
    obtain ⟨cstar, hcstar⟩ := card_pos.mp hpos
    exact ⟨cstar, (mem_sdiff.mp hcstar).1, (mem_sdiff.mp hcstar).2⟩
  have hcstar_noD : ∀ cstar ∈ SMALL L c3, cstar ∉ Uu → ∀ z ∈ (Dset L).erase u,
      degN N z ≤ need' z → ¬ matchedIn (N cstar) z := by
    intro cstar _ hcstar_notU z hzDe hzle hzm
    have hzC : z ∈ CritOther := hCrit_mem z hzDe hzle
    have hz_U : (Uu.filter fun c => matchedIn (N c) z).card = need' z := by
      have he := hCrit_eq z hzDe; rwa [if_pos hzC] at he
    have hsub : insert cstar (Uu.filter fun c => matchedIn (N c) z) ⊆
        univ.filter fun c : Fin 7 => matchedIn (N c) z :=
      insert_subset (mem_filter.mpr ⟨mem_univ _, hzm⟩)
        (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hcstar_notU (mem_filter.mp h).1)] at hc
    change (Uu.filter fun c => matchedIn (N c) z).card + 1 ≤ degN N z at hc
    omega
  have hXB_le1 : ((N2 L u).filter fun w => ∃ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∈ N c').card ≤ 1 := by
    have hpart := card_filter_add_card_filter_not (s := N2 L u)
      (fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c')
    have heq : ((N2 L u).filter fun w => ∃ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∈ N c') =
        (N2 L u).filter fun w => ¬ ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c' := by
      ext w; simp
    rw [heq]; rw [← hRu_eq] at hpart; omega
  exact small_eq6_kill L b₁ hsize hlin hcov hb₁L hb₁4 hb3 c3 hc3 hc6 need' hVN hopt_s
    huD' hu_lt hz₁De hz₁_nb1 hz₁d3 hz₁_deg3 hz₁need3 Uu
    hUu_sub_S hU3 hUu_u
    hUu_z₁ hRu_z₁ hcstar_ex hcstar_noD hXB_le1

/-- Cases 1 and 2 (`defV u ∈ {3, 2}`) of `exists_small_cover` with lean opaque binders. -/
lemma small_cover_case12 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L)
    (need' : Fin 13 → ℕ)
    {N : Fin 7 → Finset (Finset (Fin 13))}
    {u : Fin 13} (huD' : u ∈ Dset L)
    (hneedu : need' u = (2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0)) - bCount L c3 u)
    (hu_lt : degN N u < need' u)
    (FSu Uu Gu Bu Bu0 Bu1 : Finset (Fin 7))
    (Ru XB0 XB1 CritOther : Finset (Fin 13))
    (LHS RHS : ℕ)
    (hU_card : Uu.card + degN N u = FSu.card)
    (hUu_sub_Gu : Uu ⊆ Gu)
    (hGu_Bu : Gu.card + Bu.card = FSu.card)
    (hBu_split : Bu0.card + Bu1.card = Bu.card)
    (hRu_card : Ru.card + degN N u = (N2 L u).card)
    (hXB1_card : XB1.card = Bu1.card)
    (hXB1_sub_Crit : XB1 ⊆ CritOther)
    (hCrit_sub : CritOther ⊆ (Dset L).erase u)
    (hLHS_le_RHS : LHS ≤ RHS)
    (hsum_def_other : ∑ z ∈ (Dset L).erase u, defV L z = 5 - defV L u)
    (hDe_pos : 1 ≤ ((Dset L).erase u).card)
    (hDe_le_def : ((Dset L).erase u).card ≤ 5 - defV L u)
    (hneed'_le_b1 : ∀ z ∈ Dset L, 1 ≤ bCount L c3 z → need' z + 1 ≤ 2 * defV L z)
    (_hneed'_le_0 : ∀ z ∈ Dset L, need' z ≤ 2 * defV L z)
    (hsum_need'_bound :
      ∑ z ∈ (Dset L).erase u, need' z + ((Dset L).erase u).card + (if s ∈ b₁ ∧ s ∈ (Dset L).erase u then 1 else 0) ≤
      2 * (5 - defV L u) + (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card)
    (hb0_other_le : (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card ≤
      (if bCount L c3 u = 0 then 0 else 1))
    (hRHS_le_sum : RHS + XB1.card ≤ ∑ z ∈ (Dset L).erase u, need' z)
    (hRHS_le_mul : RHS ≤ ((Dset L).erase u).card * Gu.card)
    (hLHS_u_gu : Uu.card * ((Ru ∪ XB0).card - 6) + (Gu \ Uu).card * (Ru.card - 6) ≤ LHS)
    (hRuXB0_card : (Ru ∪ XB0).card = Ru.card + Bu0.card)
    (hG_sdiff_card : (Gu \ Uu).card + Uu.card = Gu.card)
    (hN2u_f : (N2 L u).card + 2 * d3 L u + (if u ∈ b₁ then 1 else 0) = 12)
    (hFSu_f : FSu.card + bCount L c3 u + d3 L u = 6 + (if u ∈ b₁ then 1 else 0))
    (hdef : defV L u = 3 ∨ defV L u = 2) :
    False := by
  have hUu_le_Gu : Uu.card ≤ Gu.card := card_le_card hUu_sub_Gu
  rcases hdef with hdef3 | hdef2
  ·
    have hud3 : d3 L u = 0 := by dsimp [defV] at hdef3; omega
    have hu_nb1 : u ∉ b₁ := fun h => by
      have hp : 0 < d3 L u := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, h⟩⟩
      omega
    have hbu_ge1 : 1 ≤ bCount L c3 u := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
      (by rw [if_neg hu_nb1, hud3]; omega)
    rw [if_neg hu_nb1, hud3] at hN2u_f hFSu_f
    rw [if_neg (fun h => hu_nb1 h.2), hdef3] at hneedu
    -- Notice: RHS ≤ 3 - XB1.card AND RHS ≤ 2 * Gu.card!
    have hRHS_le3 : RHS + XB1.card ≤ 3 := by
      by_cases hDe1 : ((Dset L).erase u).card = 1
      · obtain ⟨z, hz_eq⟩ := card_eq_one.mp hDe1
        have hzDe : z ∈ (Dset L).erase u := by rw [hz_eq]; exact mem_singleton_self z
        have hzdef2 : defV L z = 2 := by rw [hz_eq, sum_singleton] at hsum_def_other; omega
        have hzd3 : d3 L z = 1 := by dsimp [defV] at hzdef2; omega
        have hbz1 : 1 ≤ bCount L c3 z := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal (by omega)
        have hnz3 := hneed'_le_b1 z (mem_erase.mp hzDe).2 hbz1
        rw [hz_eq, sum_singleton] at hRHS_le_sum; omega
      · have hDe2 : ((Dset L).erase u).card = 2 := by omega
        rw [if_neg (by omega : bCount L c3 u ≠ 0)] at hb0_other_le
        omega
    have hLHS_ge : Gu.card * (Ru.card - 6) + Uu.card * Bu0.card ≤ LHS := by
      rw [hRuXB0_card] at hLHS_u_gu
      have hR6 : 6 ≤ Ru.card := by omega
      have hmul : Uu.card * (Ru.card + Bu0.card - 6) + (Gu \ Uu).card * (Ru.card - 6) =
          Gu.card * (Ru.card - 6) + Uu.card * Bu0.card := by
        have hadd : Ru.card + Bu0.card - 6 = (Ru.card - 6) + Bu0.card := by omega
        rw [hadd, mul_add]
        have htot : Uu.card * (Ru.card - 6) + (Gu \ Uu).card * (Ru.card - 6) = Gu.card * (Ru.card - 6) := by
          rw [← add_mul, add_comm, hG_sdiff_card]
        omega
      omega
    -- If Gu.card ≥ 2: LHS ≥ 2 * (Ru.card - 6) ≥ 2 * 2 = 4 > 3 ≥ RHS!
    -- If Gu.card = 1: Uu.card = 1, degN N u = FSu.card - 1 = 5 - bCount u, Ru.card - 6 = 1 + bCount u!
    --   * If bCount u ≥ 2: Ru.card - 6 ≥ 3, while RHS ≤ 2 * 1 = 2 < 3!
    --   * If bCount u = 1: Bu.card = FSu.card - 1 = 4, XB1.card = Bu1.card ≤ 2 ⇒ Bu0.card ≥ 2 ⇒ LHS ≥ 2 + 2 = 4 > 2 ≥ RHS!
    have hU_ge1 : 1 ≤ Uu.card := by omega
    by_cases hG2 : 2 ≤ Gu.card
    · have hR_ge8 : 8 ≤ Ru.card := by omega
      have : 4 ≤ Gu.card * (Ru.card - 6) := by
        calc 4 = 2 * 2 := by norm_num
          _ ≤ Gu.card * (Ru.card - 6) := Nat.mul_le_mul hG2 (by omega)
      omega
    · have hG1 : Gu.card = 1 := by omega
      have hU1 : Uu.card = 1 := by omega
      have hRHS_le2 : RHS ≤ 2 := by
        have : ((Dset L).erase u).card * Gu.card ≤ 2 := by rw [hG1]; omega
        omega
      by_cases hbu2 : 2 ≤ bCount L c3 u
      · have hR_ge9 : 9 ≤ Ru.card := by omega
        have : 3 ≤ Gu.card * (Ru.card - 6) := by rw [hG1]; omega
        omega
      · have hbu1 : bCount L c3 u = 1 := by omega
        have hXB1_le2 : XB1.card ≤ 2 := (card_le_card (hXB1_sub_Crit.trans hCrit_sub)).trans (by omega)
        have hBu0_ge2 : 2 ≤ Bu0.card := by omega
        have hR_ge8 : 8 ≤ Ru.card := by omega
        have : 4 ≤ Gu.card * (Ru.card - 6) + Uu.card * Bu0.card := by rw [hG1, hU1]; omega
        omega
  ·
    have hud3 : d3 L u = 1 := by dsimp [defV] at hdef2; omega
    have hbu_ge1 : 1 ≤ bCount L c3 u := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal (by omega)
    rw [if_neg (by omega : bCount L c3 u ≠ 0)] at hb0_other_le
    -- Upper bound on RHS:
    --   * If |(Dset L).erase u| = 1: unique z has defV z = 3, RHS ≤ Gu.card!
    --   * If |(Dset L).erase u| ≥ 2: ∑ need' z ≤ 6 - 2 - (if s ∈ b₁ ∧ s ∈ (Dset L).erase u then 1 else 0) + 1 = 5 - (if s ∈ b₁ ∧ s ∈ (Dset L).erase u then 1 else 0)!
    have hRHS_bd : RHS + XB1.card + (if s ∈ b₁ ∧ s ∈ (Dset L).erase u then 1 else 0) ≤ 5 ∨ RHS ≤ Gu.card := by
      by_cases hDe1 : ((Dset L).erase u).card = 1
      · right; rw [hDe1, one_mul] at hRHS_le_mul; exact hRHS_le_mul
      · left; omega
    have hLHS_ge : Gu.card * (Ru.card - 6) + Uu.card * Bu0.card ≤ LHS := by
      rw [hRuXB0_card] at hLHS_u_gu
      have hR6 : 6 ≤ Ru.card := by
        split_ifs at hN2u_f hneedu <;> omega
      have hmul : Uu.card * (Ru.card + Bu0.card - 6) + (Gu \ Uu).card * (Ru.card - 6) =
          Gu.card * (Ru.card - 6) + Uu.card * Bu0.card := by
        have hadd : Ru.card + Bu0.card - 6 = (Ru.card - 6) + Bu0.card := by omega
        rw [hadd, mul_add]
        have htot : Uu.card * (Ru.card - 6) + (Gu \ Uu).card * (Ru.card - 6) = Gu.card * (Ru.card - 6) := by
          rw [← add_mul, add_comm, hG_sdiff_card]
        omega
      omega
    by_cases hub1 : u ∈ b₁
    · rw [if_pos hub1, hud3] at hN2u_f hFSu_f
      by_cases hus : u = s
      · rw [if_pos ⟨hus, hub1⟩, hdef2] at hneedu
        -- Uu.card ≥ 4, Ru.card ≥ 7 (in fact Ru.card ≥ 7 + (need' u - 1 - degN N u) ≥ 7, and FSu.card - degN N u ≥ 4)!
        have hU4 : 4 ≤ Uu.card := by omega
        have hR7 : 7 ≤ Ru.card := by omega
        have hG4 : 4 ≤ Gu.card := by omega
        -- Actually wait: if bCount u = 1, need' u = 2, FSu.card = 5, degN N u ≤ 1, Ru.card ≥ 8, Gu.card ≥ 4 ⇒ LHS ≥ 8 > 5 and > Gu.card!
        -- If bCount u = 2, need' u = 1, FSu.card = 4, degN N u = 0, Ru.card = 9, Gu.card = 4 ⇒ LHS ≥ 12 > 5 and > 4!
        have hR8 : 8 ≤ Ru.card := by omega
        have h1 : 2 * Gu.card ≤ Gu.card * (Ru.card - 6) := by
          rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
        rcases hRHS_bd with h5 | hG <;> omega
      · rw [if_neg (fun h => hus h.1), hdef2] at hneedu
        -- u ∈ b₁, u ≠ s ⇒ s ∈ b₁ ∧ s ∈ (Dset L).erase u!
        have hs_mem := hs_inD ⟨u, mem_inter.mpr ⟨hub1, huD'⟩⟩
        have hsDe : s ∈ b₁ ∧ s ∈ (Dset L).erase u :=
          ⟨(mem_inter.mp hs_mem).1, mem_erase.mpr ⟨fun h => hus h.symm, (mem_inter.mp hs_mem).2⟩⟩
        rw [if_pos hsDe] at hRHS_bd
        -- Uu.card ≥ 3, Gu.card ≥ 3, Ru.card ≥ 7!
        have hU3 : 3 ≤ Uu.card := by omega
        have hG3 : 3 ≤ Gu.card := by omega
        have hR7 : 7 ≤ Ru.card := by omega
        -- Wait: if Ru.card ≥ 8 (i.e. degN N u ≤ 1, or bCount u ≥ 2): LHS ≥ 2 * Gu.card ≥ 6 > 4 and > Gu.card!
        -- If Ru.card = 7: then degN N u = 2, bCount u = 1, need' u = 3, FSu.card = 5, Uu.card = 3!
        --   * If Gu.card ≥ 4: LHS ≥ 4 + ... Wait: if RHS ≤ Gu.card (when |(Dset L).erase u| = 1, defV z = 3),
        --     WAIT: when |(Dset L).erase u| = 1, does s ∈ (Dset L).erase u have defV s = 3?! IMPOSSIBLE because s ∈ b₁ ⇒ d3 s ≥ 1 ⇒ defV s ≤ 2!!
        have hDe_ge2 : 2 ≤ ((Dset L).erase u).card := by
          by_contra hlt2
          have hDe1 : ((Dset L).erase u).card = 1 := by omega
          have hseq : (Dset L).erase u = {s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hsDe.2) (by rw [card_singleton]; omega)).symm
          rw [hseq, sum_singleton] at hsum_def_other
          have hsd1 : 1 ≤ d3 L s := card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hsDe.1⟩⟩
          dsimp [defV] at hsum_def_other; omega
        -- So ALWAYS RHS + XB1.card + 1 ≤ 5, i.e., RHS + XB1.card ≤ 4!
        have hRHS4 : RHS + XB1.card ≤ 4 := by
          rw [if_pos hsDe] at hsum_need'_bound; omega
        by_cases hR8 : 8 ≤ Ru.card
        · have : 6 ≤ Gu.card * (Ru.card - 6) := by
            calc 6 = 3 * 2 := by norm_num
              _ ≤ Gu.card * (Ru.card - 6) := Nat.mul_le_mul hG3 (by omega)
          omega
        · have hR7' : Ru.card = 7 := by omega
          have hdeg2 : degN N u = 2 := by omega
          have hbu1 : bCount L c3 u = 1 := by omega
          -- Gu.card + Bu0.card + XB1.card = FSu.card = 5!
          -- And LHS ≥ Gu.card * 1 + 3 * Bu0.card!
          -- If Gu.card = 5: LHS ≥ 5 > 4 ≥ RHS!
          -- If Gu.card = 4: Bu0.card + XB1.card = 1:
          --   if Bu0.card = 1 ⇒ LHS ≥ 4 + 3 = 7 > 4; if XB1.card = 1 ⇒ RHS ≤ 3 < 4 ≤ LHS!
          -- If Gu.card = 3: Bu0.card + XB1.card = 2:
          --   if Bu0.card ≥ 1 ⇒ LHS ≥ 3 + 3 = 6 > 4; if Bu0.card = 0 ⇒ XB1.card = 2 ⇒ RHS ≤ 2 < 3 ≤ LHS!
          have hG_ge3 : 3 ≤ Gu.card := by omega
          have hsum5 : Gu.card + Bu0.card + XB1.card = 5 := by omega
          have hL : Gu.card + 3 * Bu0.card ≤ LHS := by
            have : Gu.card * 1 + Uu.card * Bu0.card ≤ LHS := by rwa [hR7'] at hLHS_ge
            have : 3 * Bu0.card ≤ Uu.card * Bu0.card := Nat.mul_le_mul_right _ hU3
            omega
          omega
    · -- u ∉ b₁, defV u = 2: hN2u_f gives (N2 u).card = 10, FSu.card = 5 - bCount u, need' u = 4 - bCount u!
      rw [if_neg hub1, hud3] at hN2u_f hFSu_f
      rw [if_neg (fun h => hub1 h.2), hdef2] at hneedu
      have hU2 : 2 ≤ Uu.card := by omega
      have hG2 : 2 ≤ Gu.card := by omega
      have hR8 : 8 ≤ Ru.card := by omega
      -- LHS ≥ 2 * Gu.card + 2 * Bu0.card!
      have hL : 2 * Gu.card + 2 * Bu0.card ≤ LHS := by
        have h1 : Gu.card * 2 ≤ Gu.card * (Ru.card - 6) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 2 * Bu0.card ≤ Uu.card * Bu0.card := Nat.mul_le_mul_right _ hU2
        omega
      rcases hRHS_bd with h5 | hG
      · -- RHS + XB1.card ≤ 5!
        -- If Gu.card ≥ 3: LHS ≥ 6 > 5 ≥ RHS!
        -- If Gu.card = 2: Uu.card = 2, so degN N u = FSu.card - 2 = 3 - bCount u!
        --   * If bCount u ≥ 2: Ru.card = 10 - (3 - bCount u) ≥ 9 ⇒ LHS ≥ 2 * 3 = 6 > 5!
        --   * If bCount u = 1: FSu.card = 4, Bu0.card + XB1.card = 2!
        --     If Bu0.card ≥ 1 ⇒ LHS ≥ 4 + 2 = 6 > 5; if Bu0.card = 0 ⇒ XB1.card = 2 ⇒ RHS ≤ 3 < 4 ≤ LHS!
        by_cases hG3 : 3 ≤ Gu.card
        · omega
        · have hG2' : Gu.card = 2 := by omega
          by_cases hbu2 : 2 ≤ bCount L c3 u
          · have hR9 : 9 ≤ Ru.card := by omega
            have : 6 ≤ Gu.card * (Ru.card - 6) := by rw [hG2']; omega
            omega
          · have hbu1 : bCount L c3 u = 1 := by omega
            omega
      · omega

/-- Case 3 (`defV u = 1`) of `exists_small_cover` with lean opaque binders. -/
lemma small_cover_case3 (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L)
    (need' : Fin 13 → ℕ)
    {N : Fin 7 → Finset (Finset (Fin 13))}
    {u : Fin 13} (huD' : u ∈ Dset L)
    (hneedu : need' u = (2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0)) - bCount L c3 u)
    (hu_lt : degN N u < need' u)
    (FSu Uu Gu Bu Bu0 Bu1 : Finset (Fin 7))
    (Ru XB0 XB1 CritOther : Finset (Fin 13))
    (LHS RHS : ℕ)
    (hU_card : Uu.card + degN N u = FSu.card)
    (hUu_sub_Gu : Uu ⊆ Gu)
    (hGu_Bu : Gu.card + Bu.card = FSu.card)
    (hBu_split : Bu0.card + Bu1.card = Bu.card)
    (hRu_sub_N2 : Ru ⊆ N2 L u)
    (hRu_card : Ru.card + degN N u = (N2 L u).card)
    (hXB1_card : XB1.card = Bu1.card)
    (hRHS_def : RHS = ∑ c ∈ Gu, (CritOther.filter (matchedIn (N c))).card)
    (h_b1c_boost : Bu1.card = 1 → bCount L c3 u = 0 → degN N u = 1 → Uu.card = 3 → Gu.card = 3 →
      ∀ c ∈ Uu, 2 ≤ (CritOther.filter (matchedIn (N c))).card)
    (hLHS_le_RHS : LHS ≤ RHS)
    (hsum_def_other : ∑ z ∈ (Dset L).erase u, defV L z = 5 - defV L u)
    (hsum_need'_bound :
      ∑ z ∈ (Dset L).erase u, need' z + ((Dset L).erase u).card + (if s ∈ b₁ ∧ s ∈ (Dset L).erase u then 1 else 0) ≤
      2 * (5 - defV L u) + (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card)
    (hb0_other_le : (((Dset L).erase u).filter fun z => bCount L c3 z = 0).card ≤
      (if bCount L c3 u = 0 then 0 else 1))
    (hRHS_le_sum : RHS + XB1.card ≤ ∑ z ∈ (Dset L).erase u, need' z)
    (hLHS_ge_Uu : Uu.card * ((Ru ∪ XB0).card - 6) ≤ LHS)
    (hG_bds : Gu.card * (Ru.card - 6) ≤ ∑ c ∈ Gu, (Ru ∩ Fc L c3 c).card ∧
      (Ru ∩ b₁).card * (Gu.card - 2) + (Ru \ b₁).card * (Gu.card - 3) ≤
        ∑ c ∈ Gu, (Ru ∩ Fc L c3 c).card)
    (hLHS_ge_comb : ∑ c ∈ Gu, (Ru ∩ Fc L c3 c).card ≤ LHS)
    (hRuXB0_card : (Ru ∪ XB0).card = Ru.card + Bu0.card)
    (hN2u_f : (N2 L u).card + 2 * d3 L u + (if u ∈ b₁ then 1 else 0) = 12)
    (hFSu_f : FSu.card + bCount L c3 u + d3 L u = 6 + (if u ∈ b₁ then 1 else 0))
    (hdef1 : defV L u = 1)
    (hkill_eq6_in : u ∉ b₁ → 2 ≤ ((Dset L).erase u).card →
      Uu.card = 3 → Gu.card = 3 → Bu1.card = 0 → degN N u ≤ 1 → 6 ≤ LHS → False) :
    False := by
  have hUu_le_Gu : Uu.card ≤ Gu.card := card_le_card hUu_sub_Gu
  have hDe_pos : 1 ≤ ((Dset L).erase u).card := by
    by_contra h0
    have hemp : (Dset L).erase u = ∅ := card_eq_zero.mp (by omega)
    rw [hemp, sum_empty] at hsum_def_other; omega
  have hud3 : d3 L u = 2 := by dsimp [defV] at hdef1; omega
  have hDe_ge2 : 2 ≤ ((Dset L).erase u).card := by
    by_contra hlt2
    have hDe1 : ((Dset L).erase u).card = 1 := by omega
    obtain ⟨z, hz_eq⟩ := card_eq_one.mp hDe1
    rw [hz_eq, sum_singleton] at hsum_def_other
    have : defV L z ≤ 3 := by dsimp [defV]; omega
    omega
  by_cases hub1 : u ∈ b₁
  · -- Subcase 3A: u ∈ b₁, defV u = 1 ⇒ bCount u ≥ 1, need' u = 1, degN N u = 0, u ≠ s, Uu.card = Gu.card = 4, Ru.card = 7!
    have hbu_ge1 : 1 ≤ bCount L c3 u := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
      (by rw [if_pos hub1, hud3])
    have hus : u ≠ s := fun h => by
      rw [if_pos ⟨h, hub1⟩, hdef1] at hneedu; omega
    rw [if_neg (fun h => hus h.1), hdef1] at hneedu
    have hbu1 : bCount L c3 u = 1 := by omega
    have hdeg0 : degN N u = 0 := by omega
    rw [if_pos hub1, hud3] at hN2u_f hFSu_f
    have hU4 : Uu.card = 4 := by omega
    have hG4 : Gu.card = 4 := by omega
    have hR7 : Ru.card = 7 := by omega
    -- Vertex double-count on Gu (card 4) and Ru (card 7): LHS ≥ 7 * (4 - 3) = 7!
    have hL7 : 7 ≤ LHS := by
      have h1 := hG_bds.2
      rw [hG4] at h1
      have hpart := card_sdiff_add_card_inter Ru b₁
      omega
    -- Meanwhile s ∈ b₁ ∧ s ∈ (Dset L).erase u gives ∑ need' z ≤ 8 - 2 - 1 + 1 = 6 < 7!
    have hs_mem := hs_inD ⟨u, mem_inter.mpr ⟨hub1, huD'⟩⟩
    have hsDe : s ∈ b₁ ∧ s ∈ (Dset L).erase u :=
      ⟨(mem_inter.mp hs_mem).1, mem_erase.mpr ⟨fun h => hus h.symm, (mem_inter.mp hs_mem).2⟩⟩
    rw [if_pos hsDe] at hsum_need'_bound
    rw [if_neg (by omega : bCount L c3 u ≠ 0)] at hb0_other_le
    omega
  · -- Subcase 3B: u ∉ b₁, defV u = 1!
    rw [if_neg hub1, hud3] at hN2u_f hFSu_f
    rw [if_neg (fun h => hub1 h.2), hdef1] at hneedu
    have hb1_N2_ge2 : 2 ≤ (b₁ ∩ N2 L u).card := by
      have h := card_b1_inter_N2_ge L b₁ hsize hlin hcov hb₁L hb₁4 hub1; omega
    have hkill_eq6 := hkill_eq6_in hub1 hDe_ge2
    -- Now finish Subcase 3B: bCount u = 1 vs bCount u = 0!
    by_cases hbu0 : bCount L c3 u = 0
    · -- bCount u = 0: need' u = 2, FSu.card = 4, degN N u ∈ {0, 1}, and every z ∈ (Dset L).erase u has bCount z ≥ 1!
      rw [hbu0] at hFSu_f hneedu
      rw [if_pos hbu0] at hb0_other_le
      by_cases hk0 : degN N u = 0
      · -- k = 0: Uu.card = Gu.card = 4, Ru = N2 u (card 8, ≥ 2 in b₁)!
        have hU4 : Uu.card = 4 := by omega
        have hG4 : Gu.card = 4 := by omega
        have hR8 : Ru.card = 8 := by omega
        have hRu_eq' : Ru = N2 L u := eq_of_subset_of_card_le hRu_sub_N2 (by omega)
        have hL10 : 10 ≤ LHS := by
          have h1 := hG_bds.2
          rw [hG4, hRu_eq'] at h1
          have h2 := hLHS_ge_comb
          rw [hRu_eq'] at h2
          have hpart := card_sdiff_add_card_inter (N2 L u) b₁
          rw [inter_comm] at hb1_N2_ge2
          omega
        -- RHS ≤ ∑ need' z ≤ 8 - 2 = 6 < 10!
        omega
      · -- k = 1: Uu.card = 3, Ru.card = 7, Gu.card ∈ {3, 4}!
        have hk1 : degN N u = 1 := by omega
        have hU3 : Uu.card = 3 := by omega
        have hR7 : Ru.card = 7 := by omega
        by_cases hG4 : Gu.card = 4
        · -- g = 4: |Ru ∩ b₁| ≥ 1 ⇒ LHS ≥ 1*(4-2) + 6*(4-3) = 8 > 6 ≥ RHS!
          have hRb1_ge1 : 1 ≤ (Ru ∩ b₁).card := by
            have hsub : b₁ ∩ N2 L u ⊆ (Ru ∩ b₁) ∪ (N2 L u \ Ru) := fun w hw => by
              by_cases hR : w ∈ Ru
              · exact mem_union_left _ (mem_inter.mpr ⟨hR, (mem_inter.mp hw).1⟩)
              · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hw).2, hR⟩)
            have h1 := (card_le_card hsub).trans (card_union_le _ _)
            have h2 : (N2 L u \ Ru).card = 1 := by
              rw [card_sdiff_of_subset hRu_sub_N2]; omega
            omega
          have hL8 : 8 ≤ LHS := by
            have h1 := hG_bds.2
            rw [hG4] at h1
            have hpart := card_sdiff_add_card_inter Ru b₁
            omega
          omega
        · -- g = 3: Bu0.card + Bu1.card = 1!
          have hG3 : Gu.card = 3 := by omega
          by_cases hB1c1 : Bu1.card = 1
          · -- b1c = 1: by h_b1c_boost, 6 ≤ RHS, while RHS + 1 ≤ ∑ need' z ≤ 6 ⇒ RHS ≤ 5 < 6!
            have hGu_eq_Uu : Gu = Uu := (eq_of_subset_of_card_le hUu_sub_Gu (by omega)).symm
            have hRHS_ge6 : 6 ≤ RHS := by
              rw [hRHS_def, hGu_eq_Uu]
              calc 6 = ∑ _c ∈ Uu, 2 := by rw [sum_const, hU3]; norm_num
                _ ≤ ∑ c ∈ Uu, (CritOther.filter (matchedIn (N c))).card :=
                  sum_le_sum (h_b1c_boost hB1c1 hbu0 hk1 hU3 hG3)
            omega
          · -- b1c = 0, b0 = 1: Ru ∪ XB0 has card 8, so LHS ≥ 3 * (8 - 6) = 6 ⇒ hkill_eq6!
            have hB1c0 : Bu1.card = 0 := by omega
            have hB0c1 : Bu0.card = 1 := by omega
            have hL6 : 6 ≤ LHS := by
              have h1 := hLHS_ge_Uu; rw [hRuXB0_card, hU3, hR7, hB0c1] at h1; omega
            exact hkill_eq6 hU3 hG3 hB1c0 (by omega) hL6
    · -- bCount u = 1: need' u = 1, degN N u = 0, Uu.card = Gu.card = 3, Bu1.card = 0, Ru.card = 8 ⇒ LHS ≥ 6 ⇒ hkill_eq6!
      have hbu1 : bCount L c3 u = 1 := by omega
      have hdeg0 : degN N u = 0 := by omega
      have hU3 : Uu.card = 3 := by omega
      have hG3 : Gu.card = 3 := by omega
      have hB1c0 : Bu1.card = 0 := by omega
      have hR8 : Ru.card = 8 := by omega
      have hL6 : 6 ≤ LHS := by
        have h1 := hLHS_ge_Uu; rw [hRuXB0_card, hU3, hR8] at h1; omega
      exact hkill_eq6 hU3 hG3 hB1c0 (by omega) hL6


/-- Part 2 main theorem: there exists a valid family on `SMALL` covering `need' v` for all `v ∈ D`. -/
lemma exists_small_cover (L : Finset (Finset (Fin 13))) (b₁ : Finset (Fin 13))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2)
    (s : Fin 13) (hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L) :
    ∃ N : Fin 7 → Finset (Finset (Fin 13)),
      ValidOn L c3 (SMALL L c3) N ∧
      ∀ v ∈ Dset L, (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v ≤ degN N v := by
  let D := Dset L
  let need' : Fin 13 → ℕ := fun v =>
    if v ∈ D then (2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0)) - bCount L c3 v else 0
  have hEmpty : ValidOn L c3 (SMALL L c3) (fun _ => ∅) :=
    { matchAt := fun _ => ⟨empty_subset _, fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩
      pdisj := fun _ _ _ => disjoint_empty_left _
      supp := fun _ _ => rfl }
  have hB : ∀ N, ValidOn L c3 (SMALL L c3) N → totalEdges N ≤ 1000 := fun N hN =>
    (totalEdges_le_bound hN).trans (by
      have hL2 : (L2 L).card ≤ 78 := by
        have h1 : (L2 L).card ≤ ((univ : Finset (Fin 13)).powersetCard 2).card :=
          card_le_card fun e he => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp he).2⟩
        rw [card_powersetCard, card_univ, Fintype.card_fin] at h1; exact h1
      omega)
  obtain ⟨N, hVN, hopt_s, hopt_m⟩ := exists_opt_family D need' (ValidOn L c3 (SMALL L c3)) hB ⟨_, hEmpty⟩
  refine ⟨N, hVN, fun u huD => ?_⟩
  by_contra hlt
  push Not at hlt
  have huD' : u ∈ D := huD
  have hneedu : need' u = (2 * defV L u - (if u = s ∧ u ∈ b₁ then 1 else 0)) - bCount L c3 u := if_pos huD'
  have hu_lt : degN N u < need' u := by omega
  have hopt_c : ∀ c : Fin 7, ∀ N', ValidOn L c3 (SMALL L c3) N' →
      (∀ c' ∈ SMALL L c3, c' ≠ c → N' c' = N c') → scoreOn D need' N' ≤ scoreOn D need' N :=
    fun _ N' hV' _ => hopt_s N' hV'
  have hopt_mc : ∀ c : Fin 7, ∀ N', ValidOn L c3 (SMALL L c3) N' →
      (∀ c' ∈ SMALL L c3, c' ≠ c → N' c' = N c') →
      scoreOn D need' N' = scoreOn D need' N → totalEdges N ≤ totalEdges N' :=
    fun _ N' hV' _ => hopt_m N' hV'
  -- Define Uu, UsedU, CritOther, Gu, Bu, Bu0, Bu1, Ru, XB0, XB1
  let FSu := freeSmall L c3 u
  let Uu := FSu.filter fun c => ¬ matchedIn (N c) u
  let UsedU := FSu.filter fun c => matchedIn (N c) u
  let CritOther := (D.erase u).filter fun z => degN N z ≤ need' z
  let Gu := Uu ∪ UsedU.filter fun c' =>
    ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ ∃ c ∈ Uu, x ∈ Fc L c3 c ∧ ¬ matchedIn (N c) x
  let Bu := FSu \ Gu
  let Bu0 := Bu.filter fun c' => ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ x ∉ CritOther
  let Bu1 := Bu.filter fun c' => ∃ x, ({u, x} : Finset (Fin 13)) ∈ N c' ∧ x ∈ CritOther
  let Ru := (N2 L u).filter fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c'
  let XB0 := univ.filter fun x : Fin 13 => ∃ c' ∈ Bu0, ({u, x} : Finset (Fin 13)) ∈ N c'
  let XB1 := univ.filter fun x : Fin 13 => ∃ c' ∈ Bu1, ({u, x} : Finset (Fin 13)) ∈ N c'
  -- Basic set relations & cardinalities
  have hUsed_card : UsedU.card = degN N u := by
    congr 1; ext c; simp only [UsedU, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro hm
      have hcS : c ∈ SMALL L c3 := by
        by_contra hnot
        obtain ⟨e, he, _⟩ := hm; rw [hVN.supp c hnot] at he; exact notMem_empty e he
      obtain ⟨e, he, hue⟩ := hm
      exact ⟨mem_filter.mpr ⟨hcS, (hVN.matchAt c).inFc e he hue⟩, ⟨e, he, hue⟩⟩
  have hU_card : Uu.card + degN N u = FSu.card := by
    rw [← hUsed_card, add_comm]; exact card_filter_add_card_filter_not _
  have hGu_sub : Gu ⊆ FSu := union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))
  have hUu_sub_Gu : Uu ⊆ Gu := subset_union_left
  have hGu_sdiff : Gu \ Uu ⊆ UsedU := fun c hc => by
    have hm := (mem_sdiff.mp hc).1; have hn := (mem_sdiff.mp hc).2
    rcases mem_union.mp hm with h | h
    · exact (hn h).elim
    · exact (mem_filter.mp h).1
  have hBu_sub_Used : Bu ⊆ UsedU := fun c hc => by
    have hF := (mem_sdiff.mp hc).1; have hnG := (mem_sdiff.mp hc).2
    have hnm : matchedIn (N c) u := by by_contra h; exact hnG (subset_union_left (mem_filter.mpr ⟨hF, h⟩))
    exact mem_filter.mpr ⟨hF, hnm⟩
  have hGu_Bu : Gu.card + Bu.card = FSu.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hGu_sub
  have hBu_split : Bu0.card + Bu1.card = Bu.card := by
    have hdisj : Disjoint Bu0 Bu1 := disjoint_left.mpr fun c' h0 h1 => by
      obtain ⟨x₀, hx₀, hnx₀⟩ := (mem_filter.mp h0).2
      obtain ⟨x₁, hx₁, hx₁C⟩ := (mem_filter.mp h1).2
      have heq := partner_unique (hVN.matchAt c') hx₀ hx₁
      exact hnx₀ (heq ▸ hx₁C)
    have hun : Bu0 ∪ Bu1 = Bu := by
      ext c'; simp only [Bu0, Bu1, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hm : matchedIn (N c') u := (mem_filter.mp (hBu_sub_Used h)).2
        obtain ⟨x, _, hux⟩ := partner_of_matched (hVN.matchAt c') hm
        by_cases hxC : x ∈ CritOther
        · exact Or.inr ⟨h, x, hux, hxC⟩
        · exact Or.inl ⟨h, x, hux, hxC⟩
    rw [← card_union_of_disjoint hdisj, hun]
  have hRu_card : Ru.card + degN N u = (N2 L u).card := by
    have hpart := card_filter_add_card_filter_not (s := N2 L u)
      (fun w => ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c')
    have hbij : ((N2 L u).filter fun w => ¬ ∀ c' : Fin 7, ({u, w} : Finset (Fin 13)) ∉ N c').card = degN N u := by
      refine (card_bij (fun c hc => Classical.choose (partner_of_matched (hVN.matchAt c) (mem_filter.mp hc).2)) ?_ ?_ ?_).symm
      · intro c hc
        have hspec := Classical.choose_spec (partner_of_matched (hVN.matchAt c) (mem_filter.mp hc).2)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hVN.matchAt c).sub hspec.2⟩, ?_⟩
        push Not; exact ⟨c, hspec.2⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        by_contra hne
        have h1 := Classical.choose_spec (partner_of_matched (hVN.matchAt c₁) (mem_filter.mp hc₁).2)
        have h2 := Classical.choose_spec (partner_of_matched (hVN.matchAt c₂) (mem_filter.mp hc₂).2)
        exact disjoint_left.mp (hVN.pdisj c₁ c₂ hne) h1.2 (heq ▸ h2.2)
      · intro w hw
        have h := (mem_filter.mp hw).2; push Not at h
        obtain ⟨c, hc⟩ := h
        have hcm : c ∈ univ.filter fun c : Fin 7 => matchedIn (N c) u :=
          mem_filter.mpr ⟨mem_univ _, ⟨{u, w}, hc, mem_insert_self _ _⟩⟩
        refine ⟨c, hcm, ?_⟩
        have hspec := Classical.choose_spec (partner_of_matched (hVN.matchAt c) (mem_filter.mp hcm).2)
        exact partner_unique (hVN.matchAt c) hspec.2 hc
    change Ru.card + _ = (N2 L u).card at hpart; omega
  have hXB0_card : XB0.card = Bu0.card := by
    refine (card_bij (fun c' hc' => Classical.choose (mem_filter.mp hc').2) ?_ ?_ ?_).symm
    · intro c' hc'
      have hspec := Classical.choose_spec (mem_filter.mp hc').2
      exact mem_filter.mpr ⟨mem_univ _, c', hc', hspec.1⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      by_contra hne
      have h1 := Classical.choose_spec (mem_filter.mp hc₁).2
      have h2 := Classical.choose_spec (mem_filter.mp hc₂).2
      exact disjoint_left.mp (hVN.pdisj c₁ c₂ hne) h1.1 (heq ▸ h2.1)
    · intro x hx
      obtain ⟨c', hc', hux⟩ := (mem_filter.mp hx).2
      refine ⟨c', hc', ?_⟩
      have hspec := Classical.choose_spec (mem_filter.mp hc').2
      exact partner_unique (hVN.matchAt c') hspec.1 hux
  have hXB1_card : XB1.card = Bu1.card := by
    refine (card_bij (fun c' hc' => Classical.choose (mem_filter.mp hc').2) ?_ ?_ ?_).symm
    · intro c' hc'
      have hspec := Classical.choose_spec (mem_filter.mp hc').2
      exact mem_filter.mpr ⟨mem_univ _, c', hc', hspec.1⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      by_contra hne
      have h1 := Classical.choose_spec (mem_filter.mp hc₁).2
      have h2 := Classical.choose_spec (mem_filter.mp hc₂).2
      exact disjoint_left.mp (hVN.pdisj c₁ c₂ hne) h1.1 (heq ▸ h2.1)
    · intro x hx
      obtain ⟨c', hc', hux⟩ := (mem_filter.mp hx).2
      refine ⟨c', hc', ?_⟩
      have hspec := Classical.choose_spec (mem_filter.mp hc').2
      exact partner_unique (hVN.matchAt c') hspec.1 hux
  have hXB0_sub_N2 : XB0 ⊆ N2 L u := fun x hx => by
    obtain ⟨c', _, hux⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, (hVN.matchAt c').sub hux⟩
  have hRu_XB0_disj : Disjoint Ru XB0 := disjoint_left.mpr fun x hR hX => by
    obtain ⟨c', _, hux⟩ := (mem_filter.mp hX).2
    exact (mem_filter.mp hR).2 c' hux
  have hXB1_sub_Crit : XB1 ⊆ CritOther := fun x hx => by
    obtain ⟨c', hc', hux⟩ := (mem_filter.mp hx).2
    obtain ⟨x', hux', hx'C⟩ := (mem_filter.mp hc').2
    exact (partner_unique (hVN.matchAt c') hux hux') ▸ hx'C
  -- Fact 1: for every c ∈ Uu, every v ∈ (Ru ∪ XB0) ∩ Fc c is matched in N c to some z ∈ CritOther!
  have h_Uu_match : ∀ c ∈ Uu, ∀ v ∈ (Ru ∪ XB0) ∩ Fc L c3 c,
      ∃ z ∈ CritOther, ({v, z} : Finset (Fin 13)) ∈ N c := by
    intro c hcU v hv
    have hcS : c ∈ SMALL L c3 := (mem_filter.mp (mem_filter.mp hcU).1).1
    have huFc : u ∈ Fc L c3 c := (mem_filter.mp (mem_filter.mp hcU).1).2
    have hu_unm : ¬ matchedIn (N c) u := (mem_filter.mp hcU).2
    have hvFc : v ∈ Fc L c3 c := (mem_inter.mp hv).2
    rcases mem_union.mp (mem_inter.mp hv).1 with hvR | hvX
    · obtain ⟨z, hzu, _, hvz, hzcrit⟩ := op12_matched_crit hVN hcS (hopt_c c) huD' hu_lt huFc hu_unm
        (mem_filter.mp hvR).1 hvFc (mem_filter.mp hvR).2
      exact ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hzu, hzcrit.1⟩, hzcrit.2⟩, hvz⟩
    · obtain ⟨c', hc'B0, huv⟩ := (mem_filter.mp hvX).2
      have hc'Bu : c' ∈ Bu := (mem_filter.mp hc'B0).1
      have hc'notG : c' ∉ Gu := (mem_sdiff.mp hc'Bu).2
      have hv_m : matchedIn (N c) v := by
        by_contra hnot
        exact hc'notG (mem_union_right _ (mem_filter.mpr ⟨hBu_sub_Used hc'Bu, v, huv, c, hcU, hvFc, hnot⟩))
      obtain ⟨z, _, hvz⟩ := partner_of_matched (hVN.matchAt c) hv_m
      have hzu : z ≠ u := fun h => hu_unm ⟨{v, z}, hvz, h ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      have hvu : v ≠ u := mem_N2_ne L (hXB0_sub_N2 hvX)
      have hv_notCrit : ¬ isCrit D need' N v := fun ⟨hvD, hvle⟩ => by
        obtain ⟨x', hux', hnx'⟩ := (mem_filter.mp hc'B0).2
        have hveq := partner_unique (hVN.matchAt c') huv hux'
        exact hnx' (hveq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hvu, hvD⟩, hvle⟩)
      have hzcrit : isCrit D need' N z :=
        (no_noncrit_edge hVN hcS (hopt_c c) (hopt_mc c) hvz).resolve_left hv_notCrit
      exact ⟨z, mem_filter.mpr ⟨mem_erase.mpr ⟨hzu, hzcrit.1⟩, hzcrit.2⟩, hvz⟩
  have h_Uu_inj : ∀ c ∈ Uu, ((Ru ∪ XB0) ∩ Fc L c3 c).card ≤ (CritOther.filter (matchedIn (N c))).card := by
    intro c hcU
    choose! f hf using h_Uu_match c hcU
    refine card_le_card_of_injOn f (fun v hv => mem_filter.mpr
      ⟨(hf v hv).1, ⟨{v, f v}, (hf v hv).2, mem_insert_of_mem (mem_singleton_self _)⟩⟩) ?_
    intro v₁ hv₁ v₂ hv₂ heq
    exact partner_unique (hVN.matchAt c) (by rw [pair_comm]; exact (hf v₁ hv₁).2)
      (by rw [pair_comm, heq]; exact (hf v₂ hv₂).2)
  -- Fact 2: Op 3 recoloring bound on Gu \ Uu
  have h_Gu_inj : ∀ c' ∈ Gu \ Uu, (Ru ∩ Fc L c3 c').card ≤ (CritOther.filter (matchedIn (N c'))).card :=
    small_cover_Gu_inj L c3 need' hVN hopt_s huD' hu_lt
  -- Fact 3 (b1c boost):
  have h_b1c_boost : Bu1.card = 1 → bCount L c3 u = 0 → degN N u = 1 → Uu.card = 3 → Gu.card = 3 →
      ∀ c ∈ Uu, 2 ≤ (CritOther.filter (matchedIn (N c))).card :=
    small_cover_b1c_boost L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 hbal s hVN hopt_c huD' hu_lt h_Uu_match h_Uu_inj
  -- Now set up RHS and LHS!
  let RHS := ∑ c ∈ Gu, (CritOther.filter (matchedIn (N c))).card
  let LHS := ∑ c ∈ Uu, ((Ru ∪ XB0) ∩ Fc L c3 c).card + ∑ c ∈ Gu \ Uu, (Ru ∩ Fc L c3 c).card
  have hLHS_le_RHS : LHS ≤ RHS := by
    have hsplit_G : Gu = Uu ∪ (Gu \ Uu) := (union_sdiff_of_subset hUu_sub_Gu).symm
    have hdisj_G : Disjoint Uu (Gu \ Uu) := disjoint_sdiff
    have hRHS_eq : RHS = ∑ c ∈ Uu, (CritOther.filter (matchedIn (N c))).card +
        ∑ c ∈ Gu \ Uu, (CritOther.filter (matchedIn (N c))).card := by
      dsimp only [RHS]; nth_rw 1 [hsplit_G]; exact sum_union hdisj_G
    rw [hRHS_eq]
    exact Nat.add_le_add (sum_le_sum h_Uu_inj) (sum_le_sum h_Gu_inj)
  -- Upper bound on RHS: swap sums!
  have hRHS_swap : RHS = ∑ z ∈ CritOther, (Gu.filter fun c => matchedIn (N c) z).card := by
    dsimp only [RHS]
    simp only [card_eq_sum_ones]
    calc ∑ c ∈ Gu, ∑ _z ∈ CritOther.filter (matchedIn (N c)), 1
        = ∑ c ∈ Gu, ∑ z ∈ CritOther, if matchedIn (N c) z then 1 else 0 :=
          sum_congr rfl fun c _ => by rw [sum_filter]
      _ = ∑ z ∈ CritOther, ∑ c ∈ Gu, if matchedIn (N c) z then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ CritOther, ∑ _c ∈ Gu.filter (fun c => matchedIn (N c) z), 1 :=
          sum_congr rfl fun z _ => by rw [sum_filter]
  have hRHS_pt : ∀ z ∈ CritOther,
      (Gu.filter fun c => matchedIn (N c) z).card ≤
      min (need' z - (if z ∈ XB1 then 1 else 0)) Gu.card := by
    intro z hz
    refine le_min ?_ (card_le_card (filter_subset _ _))
    have hle_need : degN N z ≤ need' z := (mem_filter.mp hz).2
    by_cases hzX : z ∈ XB1
    · rw [if_pos hzX]
      obtain ⟨c', hc'B1, huz⟩ := (mem_filter.mp hzX).2
      have hc'notG : c' ∉ Gu := (mem_sdiff.mp (mem_filter.mp hc'B1).1).2
      have hsub : Gu.filter (fun c => matchedIn (N c) z) ⊆
          (univ.filter fun c : Fin 7 => matchedIn (N c) z).erase c' := fun c hc =>
        mem_erase.mpr ⟨fun h => hc'notG (h ▸ (mem_filter.mp hc).1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩⟩
      have hc'm : c' ∈ univ.filter fun c : Fin 7 => matchedIn (N c) z :=
        mem_filter.mpr ⟨mem_univ _, ⟨{u, z}, huz, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem hc'm] at h1
      change (Gu.filter fun c => matchedIn (N c) z).card ≤ degN N z - 1 at h1
      omega
    · rw [if_neg hzX, Nat.sub_zero]
      have hsub : Gu.filter (fun c => matchedIn (N c) z) ⊆ univ.filter fun c : Fin 7 => matchedIn (N c) z :=
        fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
      exact (card_le_card hsub).trans hle_need
  have hRHS_le : RHS ≤ ∑ z ∈ CritOther, min (need' z - (if z ∈ XB1 then 1 else 0)) Gu.card := by
    rw [hRHS_swap]; exact sum_le_sum hRHS_pt
  -- Useful general bounds on ∑ z ∈ D.erase u, need' z!
  have hsum_def_other : ∑ z ∈ D.erase u, defV L z = 5 - defV L u := by
    have h := sum_defV_eq L b₁ hL3 hb₁L hb₁4 hb3 hdeg
    change ∑ v ∈ D, defV L v = 5 at h
    rw [← add_sum_erase _ _ huD'] at h; omega
  have hDe_pos : 1 ≤ (D.erase u).card := by
    by_contra h0
    have hemp : D.erase u = ∅ := card_eq_zero.mp (by omega)
    rw [hemp, sum_empty] at hsum_def_other
    have : defV L u ≤ 3 := by dsimp [defV]; omega
    omega
  have hDe_le_def : (D.erase u).card ≤ 5 - defV L u := by
    have h1 : (D.erase u).card = ∑ _z ∈ D.erase u, 1 := by simp
    have h2 : ∑ _z ∈ D.erase u, 1 ≤ ∑ z ∈ D.erase u, defV L z :=
      sum_le_sum fun z hz => by have := (mem_filter.mp (mem_erase.mp hz).2).2; dsimp [defV]; omega
    omega
  -- Per-vertex upper bound on need' z for z ∈ D.erase u:
  --   * if z = s ∧ z ∈ b₁: bCount z ≥ 1, so need' z ≤ 2 * defV z - 2
  --   * else if bCount z ≥ 1: need' z ≤ 2 * defV z - 1
  --   * else (bCount z = 0, at most 1 vertex in all of Fin 13!): need' z ≤ 2 * defV z
  have hneed'_le_s : ∀ z ∈ D, z = s ∧ z ∈ b₁ → need' z + 2 ≤ 2 * defV L z := fun z hz ⟨hzs, hzb⟩ => by
    have hb1 : 1 ≤ bCount L c3 z := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
      (by rw [if_pos hzb]; exact (mem_filter.mp hz).2)
    have hzdef : 1 ≤ defV L z := by have := (mem_filter.mp hz).2; dsimp [defV]; omega
    change (if z ∈ D then (2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0)) - bCount L c3 z else 0) + 2 ≤ _
    rw [if_pos hz, if_pos ⟨hzs, hzb⟩]; omega
  have hneed'_le_b1 : ∀ z ∈ D, 1 ≤ bCount L c3 z → need' z + 1 ≤ 2 * defV L z := fun z hz hb1 => by
    have hzdef : 1 ≤ defV L z := by have := (mem_filter.mp hz).2; dsimp [defV]; omega
    change (if z ∈ D then (2 * defV L z - (if z = s ∧ z ∈ b₁ then 1 else 0)) - bCount L c3 z else 0) + 1 ≤ _
    rw [if_pos hz]; omega
  have hneed'_le_0 : ∀ z ∈ D, need' z ≤ 2 * defV L z := fun z hz => by
    change (if z ∈ D then _ else 0) ≤ _; rw [if_pos hz]; omega
  -- Clean sum bound: ∑ z ∈ D.erase u, need' z ≤ 2*(5 - defV u) - (D.erase u).card - (if s ∈ b₁ ∩ D.erase u then 1 else 0) + (if ∃ z ∈ D.erase u, bCount z = 0 then 1 else 0)!
  have hsum_need'_bound :
      ∑ z ∈ D.erase u, need' z + (D.erase u).card + (if s ∈ b₁ ∧ s ∈ D.erase u then 1 else 0) ≤
      2 * (5 - defV L u) + ((D.erase u).filter fun z => bCount L c3 z = 0).card := by
    have hpt : ∀ z ∈ D.erase u,
        need' z + 1 + (if z = s ∧ z ∈ b₁ then 1 else 0) ≤
        2 * defV L z + (if bCount L c3 z = 0 then 1 else 0) := fun z hz => by
      have hzD := (mem_erase.mp hz).2
      by_cases hzs : z = s ∧ z ∈ b₁
      · rw [if_pos hzs]
        have hb1 := bCount_ge_one_of_d3p_le_one L b₁ c3 hL3 hb₁L hb₁4 hb3 hc3 hc6 hbal
          (by rw [if_pos hzs.2]; exact (mem_filter.mp hzD).2)
        have := hneed'_le_s z hzD hzs
        rw [if_neg (by omega)]; omega
      · rw [if_neg hzs]
        by_cases hb0 : bCount L c3 z = 0
        · rw [if_pos hb0]; have := hneed'_le_0 z hzD; omega
        · rw [if_neg hb0]; have := hneed'_le_b1 z hzD (by omega); omega
    have hsum := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum] at hsum
    have hsum_b0 : (∑ z ∈ D.erase u, if bCount L c3 z = 0 then 1 else 0) =
        ((D.erase u).filter fun z => bCount L c3 z = 0).card := by
      rw [← sum_filter]; simp
    have hsum_s : (∑ z ∈ D.erase u, if z = s ∧ z ∈ b₁ then 1 else 0) =
        if s ∈ b₁ ∧ s ∈ D.erase u then 1 else 0 := by
      by_cases hs : s ∈ b₁ ∧ s ∈ D.erase u
      · rw [if_pos hs, ← add_sum_erase _ _ hs.2, if_pos ⟨rfl, hs.1⟩]
        have h0 : ∑ z ∈ (D.erase u).erase s, (if z = s ∧ z ∈ b₁ then 1 else 0) = 0 :=
          sum_eq_zero fun z hz => if_neg (fun h => (mem_erase.mp hz).1 h.1)
        omega
      · rw [if_neg hs]
        exact sum_eq_zero fun z hz => if_neg (fun ⟨hzs, hzb⟩ => hs ⟨hzs ▸ hzb, hzs ▸ hz⟩)
    rw [hsum_def_other, hsum_b0, hsum_s] at hsum
    exact hsum
  have hb0_other_le : ((D.erase u).filter fun z => bCount L c3 z = 0).card ≤
      (if bCount L c3 u = 0 then 0 else 1) := by
    have h1 := card_bCount_zero_le_one L b₁ c3 hlin hL3 hb₁L hb₁4 hb3 hc6 hbal
    by_cases hbu0 : bCount L c3 u = 0
    · rw [if_pos hbu0]
      by_contra hpos
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < ((D.erase u).filter fun z => bCount L c3 z = 0).card)
      have hsub : ({u, z} : Finset (Fin 13)) ⊆ univ.filter fun v : Fin 13 => bCount L c3 v = 0 :=
        insert_subset (mem_filter.mpr ⟨mem_univ _, hbu0⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩))
      have hc := (card_le_card hsub).trans h1
      rw [card_pair (mem_erase.mp (mem_filter.mp hz).1).1.symm] at hc; omega
    · rw [if_neg hbu0]
      exact (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩).trans h1
  -- Also: RHS ≤ (∑ z ∈ D.erase u, need' z) - XB1.card AND RHS ≤ (D.erase u).card * Gu.card!
  have hRHS_le_sum : RHS + XB1.card ≤ ∑ z ∈ D.erase u, need' z := by
    have h1 : ∑ z ∈ CritOther, min (need' z - (if z ∈ XB1 then 1 else 0)) Gu.card ≤
        ∑ z ∈ CritOther, (need' z - (if z ∈ XB1 then 1 else 0)) :=
      sum_le_sum fun _ _ => min_le_left _ _
    have h2 : ∑ z ∈ CritOther, (need' z - (if z ∈ XB1 then 1 else 0)) + XB1.card ≤
        ∑ z ∈ CritOther, need' z := by
      have hpt : ∀ z ∈ CritOther, (need' z - (if z ∈ XB1 then 1 else 0)) + (if z ∈ XB1 then 1 else 0) = need' z := fun z hz => by
        by_cases hzX : z ∈ XB1
        · rw [if_pos hzX]
          obtain ⟨c', _, huz⟩ := (mem_filter.mp hzX).2
          have hpos : 1 ≤ degN N z := card_pos.mpr ⟨c', mem_filter.mpr ⟨mem_univ _, ⟨{u, z}, huz, mem_insert_of_mem (mem_singleton_self _)⟩⟩⟩
          have hle := (mem_filter.mp hz).2
          omega
        · rw [if_neg hzX]; omega
      have hsum := sum_congr rfl hpt
      rw [sum_add_distrib] at hsum
      have hxb : (∑ z ∈ CritOther, if z ∈ XB1 then 1 else 0) = XB1.card := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hXB1_sub_Crit]; simp
      rw [hxb] at hsum; exact le_of_eq hsum
    have h3 : ∑ z ∈ CritOther, need' z ≤ ∑ z ∈ D.erase u, need' z :=
      sum_le_sum_of_subset (filter_subset _ _)
    omega
  have hRHS_le_mul : RHS ≤ (D.erase u).card * Gu.card := by
    have h1 : ∑ z ∈ CritOther, min (need' z - (if z ∈ XB1 then 1 else 0)) Gu.card ≤
        ∑ _z ∈ CritOther, Gu.card := sum_le_sum fun _ _ => min_le_right _ _
    rw [sum_const, smul_eq_mul] at h1
    have h2 : CritOther.card ≤ (D.erase u).card := card_le_card (filter_subset _ _)
    have h3 : CritOther.card * Gu.card ≤ (D.erase u).card * Gu.card := Nat.mul_le_mul_right _ h2
    omega
  -- LHS lower bounds via sum_inter_Fc_small_bounds!
  have hU_bds := sum_inter_Fc_small_bounds L b₁ c3 hb₁L hb₁4 hb3 hdeg hc3 hc6 Uu
    ((filter_subset _ _).trans (filter_subset _ _)) (Ru ∪ XB0)
  have hGU_bds := sum_inter_Fc_small_bounds L b₁ c3 hb₁L hb₁4 hb3 hdeg hc3 hc6 (Gu \ Uu)
    ((sdiff_subset.trans hGu_sub).trans (filter_subset _ _)) Ru
  have hG_bds := sum_inter_Fc_small_bounds L b₁ c3 hb₁L hb₁4 hb3 hdeg hc3 hc6 Gu
    (hGu_sub.trans (filter_subset _ _)) Ru
  have hLHS_ge_comb : ∑ c ∈ Gu, (Ru ∩ Fc L c3 c).card ≤ LHS := by
    have hsplit_G : Gu = Uu ∪ (Gu \ Uu) := (union_sdiff_of_subset hUu_sub_Gu).symm
    have hdisj_G : Disjoint Uu (Gu \ Uu) := disjoint_sdiff
    have heq : ∑ c ∈ Gu, (Ru ∩ Fc L c3 c).card =
        ∑ c ∈ Uu, (Ru ∩ Fc L c3 c).card + ∑ c ∈ Gu \ Uu, (Ru ∩ Fc L c3 c).card := by
      nth_rw 1 [hsplit_G]; exact sum_union hdisj_G
    rw [heq]
    exact Nat.add_le_add (sum_le_sum fun c _ => card_le_card (inter_subset_inter subset_union_left Subset.rfl)) le_rfl
  have hRuXB0_card : (Ru ∪ XB0).card = Ru.card + Bu0.card := by
    rw [card_union_of_disjoint hRu_XB0_disj, hXB0_card]
  have hG_sdiff_card : (Gu \ Uu).card + Uu.card = Gu.card := card_sdiff_add_card_eq_card hUu_sub_Gu
  have hN2u_f := card_N2_formula L b₁ hsize hlin hcov hb₁L hb₁4 hb3 u
  have hFSu_f : FSu.card + bCount L c3 u + d3 L u = 6 + (if u ∈ b₁ then 1 else 0) :=
    card_freeSmall_eq L b₁ c3 hb₁L hb₁4 hb3 hc3 hc6 hbal u
  have hu_def_cases : defV L u = 3 ∨ defV L u = 2 ∨ defV L u = 1 := by
    have := (mem_filter.mp huD').2; dsimp [defV]; omega
  rcases hu_def_cases with hdef3 | hdef2 | hdef1
  · exact small_cover_case12 L b₁ hL3 hb₁L hb₁4 hb3 c3 hc3 hc6 hbal s hs_inD need' huD' hneedu hu_lt
      FSu Uu Gu Bu Bu0 Bu1 Ru XB0 XB1 CritOther LHS RHS hU_card hUu_sub_Gu hGu_Bu hBu_split hRu_card
      hXB1_card hXB1_sub_Crit (filter_subset _ _) hLHS_le_RHS hsum_def_other hDe_pos hDe_le_def
      hneed'_le_b1 hneed'_le_0 hsum_need'_bound hb0_other_le hRHS_le_sum hRHS_le_mul
      (Nat.add_le_add hU_bds.1 hGU_bds.1) hRuXB0_card hG_sdiff_card hN2u_f hFSu_f (Or.inl hdef3)
  · exact small_cover_case12 L b₁ hL3 hb₁L hb₁4 hb3 c3 hc3 hc6 hbal s hs_inD need' huD' hneedu hu_lt
      FSu Uu Gu Bu Bu0 Bu1 Ru XB0 XB1 CritOther LHS RHS hU_card hUu_sub_Gu hGu_Bu hBu_split hRu_card
      hXB1_card hXB1_sub_Crit (filter_subset _ _) hLHS_le_RHS hsum_def_other hDe_pos hDe_le_def
      hneed'_le_b1 hneed'_le_0 hsum_need'_bound hb0_other_le hRHS_le_sum hRHS_le_mul
      (Nat.add_le_add hU_bds.1 hGU_bds.1) hRuXB0_card hG_sdiff_card hN2u_f hFSu_f (Or.inr hdef2)
  · exact small_cover_case3 L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 c3 hc3 hc6 hbal s hs_inD
      need' huD' hneedu hu_lt FSu Uu Gu Bu Bu0 Bu1 Ru XB0 XB1 CritOther LHS RHS
      hU_card hUu_sub_Gu hGu_Bu hBu_split (filter_subset _ _) hRu_card hXB1_card rfl
      h_b1c_boost hLHS_le_RHS hsum_def_other hsum_need'_bound hb0_other_le hRHS_le_sum
      (le_trans hU_bds.1 (Nat.le_add_right _ _)) hG_bds hLHS_ge_comb hRuXB0_card hN2u_f hFSu_f hdef1
      (fun hub1 hDe_ge2 =>
        small_cover_eq6_case L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 c3 hc3 hc6 hbal s hs_inD
          need' (fun v hv => if_pos hv) hVN hopt_s huD' hub1 hu_lt hdef1 hDe_ge2 hsum_def_other
          hneed'_le_b1 hneed'_le_0 hsum_need'_bound hb0_other_le Uu Gu Bu1 Ru XB0 XB1 CritOther LHS RHS
          hUu_sub_Gu ((filter_subset _ _).trans (filter_subset _ _))
          (fun c hc => ⟨(mem_filter.mp (mem_filter.mp hc).1).2, (mem_filter.mp hc).2⟩)
          rfl (filter_subset _ _) hRu_card hXB0_sub_N2 hXB1_card (filter_subset _ _)
          (fun z hz => (mem_filter.mp hz).2) (fun z h1 h2 => mem_filter.mpr ⟨h1, h2⟩)
          rfl rfl h_Uu_match h_Uu_inj hLHS_le_RHS hRHS_swap hRHS_pt hRHS_le hRHS_le_sum)

/-- Complete proof of `H2`! -/
theorem h2_main (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hL3 : (L3 L).card = 11)
    (_h12 : 12 ≤ ((L3 L).biUnion id).card)
    (hb₁ex : ∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, d3 L v ≤ 3)
    (c3 : ↥(L3 L) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↥(L3 L), c3 A = 6 ↔ A.1.card = 4)
    (hbal : ∀ c : Fin 7, (triplesOf L c3 c).card ≤ 2) :
    ∃ (N0 : Fin 7 → Finset (Finset (Fin 13))) (s : Fin 13),
      (∀ c, N0 c ⊆ L2 L) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↥(L3 L), ∀ e ∈ N0 (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      N0 6 = ∅ ∧
      (∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6) ∧
      (∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ≠ s →
        (∃ b ∈ L, b.card = 4 ∧ v ∈ b) →
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) := by
  obtain ⟨b₁, hb₁L, hb₁4, hb3⟩ := hb₁ex
  let s : Fin 13 := if h : (b₁ ∩ Dset L).Nonempty then h.choose else 0
  have hs_inD : (b₁ ∩ Dset L).Nonempty → s ∈ b₁ ∩ Dset L := fun h => by
    dsimp only [s]; rw [dif_pos h]; exact h.choose_spec
  obtain ⟨N₀, hV₀, hcov₀⟩ := exists_small_cover L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg
    c3 hc3 hc6 hbal s hs_inD
  obtain ⟨N, hVN, hcovN⟩ : ∃ N : Fin 7 → Finset (Finset (Fin 13)),
      ValidOn L c3 C6 N ∧
      ∀ v ∈ Dset L, 2 * defV L v - (if v = s ∧ v ∈ b₁ then 1 else 0) ≤ degN N v := by
    rcases big_small_dichotomy L b₁ c3 hL3 hb₁L hb₁4 hb3 hc6 hbal with
      ⟨hB1, _, hB0⟩ | ⟨hB2, _, hB1t⟩
    · exact extend_big_13 L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s hB1 hB0 N₀ hV₀ hcov₀
    · exact extend_two_big_10 L b₁ hsize hlin hcov hL3 hb₁L hb₁4 hb3 hdeg c3 hc3 hc6 s hs_inD hB2 hB1t N₀ hV₀ hcov₀
  refine ⟨N, s, fun c => (hVN.matchAt c).sub, fun c => (hVN.matchAt c).disj, ?_, hVN.pdisj, ?_, ?_, ?_⟩
  · intro A e he
    refine disjoint_left.mpr fun v hvA hve => ?_
    exact (mem_filter.mp ((hVN.matchAt (c3 A)).inFc e he hve)).2 A rfl hvA
  · exact hVN.supp 6 (by simp [C6])
  · intro v hv2
    have hvD : v ∈ Dset L := mem_filter.mpr ⟨mem_univ _, hv2⟩
    have hdeg_id := deg_eq_12_n4_one L b₁ hsize hlin hcov hb₁L hb₁4 hb3 v
    have hcov_v := hcovN v hvD
    have hsub : (univ.biUnion N).filter (fun e => v ∈ e) ⊆ L.filter fun e => e.card = 2 ∧ v ∈ e := by
      intro e he
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp (mem_filter.mp he).1
      have he2 := (hVN.matchAt c).sub hec
      exact mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2, (mem_filter.mp he).2⟩
    have hsd : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N =
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ (univ.biUnion N).filter (fun e => v ∈ e) := by
      ext e; simp only [mem_sdiff, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h, h1.2.2⟩⟩⟩
    rw [hsd, card_sdiff_of_subset hsub, degN_eq_card_biUnion hVN v]
    dsimp [defV] at hcov_v
    by_cases hvb1 : v ∈ b₁
    · rw [if_pos hvb1] at hdeg_id; split_ifs at hcov_v <;> omega
    · rw [if_neg hvb1] at hdeg_id; rw [if_neg (fun h => hvb1 h.2)] at hcov_v; omega
  · intro v hv2 hvs ⟨b, hbL, hb4, hvb⟩
    have hbb1 : b = b₁ := by
      by_contra hne; have := hb3 b hbL hne; omega
    have hvb1 : v ∈ b₁ := hbb1 ▸ hvb
    have hvD : v ∈ Dset L := mem_filter.mpr ⟨mem_univ _, hv2⟩
    have hdeg_id := deg_eq_12_n4_one L b₁ hsize hlin hcov hb₁L hb₁4 hb3 v
    have hcov_v := hcovN v hvD
    have hsub : (univ.biUnion N).filter (fun e => v ∈ e) ⊆ L.filter fun e => e.card = 2 ∧ v ∈ e := by
      intro e he
      obtain ⟨c, _, hec⟩ := mem_biUnion.mp (mem_filter.mp he).1
      have he2 := (hVN.matchAt c).sub hec
      exact mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2, (mem_filter.mp he).2⟩
    have hsd : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N =
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ (univ.biUnion N).filter (fun e => v ∈ e) := by
      ext e; simp only [mem_sdiff, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 h.1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun h => h2 ⟨h, h1.2.2⟩⟩⟩
    rw [hsd, card_sdiff_of_subset hsub, degN_eq_card_biUnion hVN v]
    rw [if_pos hvb1] at hdeg_id
    rw [if_neg (fun h => hvs h.1)] at hcov_v
    dsimp [defV] at hcov_v
    omega

end E19H42BetaPrecover

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro L L3 hsize hlin hcov hL3 h12 hb₁ex hdeg c3 hc3 hc6 hbal
  have hbal' : ∀ c : Fin 7, (E19H42BetaPrecover.triplesOf L c3 c).card ≤ 2 := by
    intro c
    convert hbal c
  exact E19H42BetaPrecover.h2_main L hsize hlin hcov hL3 h12 hb₁ex hdeg c3 hc3 hc6 hbal'
