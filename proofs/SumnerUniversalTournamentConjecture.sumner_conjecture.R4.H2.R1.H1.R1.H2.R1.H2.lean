import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
For six leaves, a deficient set of five leaves can force the images of three in-leaf
parents to form a directed triangle with identical external neighbourhoods. These triangles
are disjoint, and the degree band bounds their number by four. By choosing the root to be
dominated by one triangle when there are four, we can delete a vertex from every triangle
that could occur in a deficient set.
-/

namespace ProofWork.SumnerSixLeaves

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1

private lemma degree_on_add {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {C : Finset V} {x : V} (hx : x ∈ C) :
    #{y ∈ C | G.Adj x y} + #{y ∈ C | G.Adj y x} = C.card - 1 := by
  have hd : Disjoint (C.filter (G.Adj x)) (C.filter (fun y => G.Adj y x)) :=
    Finset.disjoint_left.mpr fun _ hy hz => not_adj_rev_tourn hG (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have hu : C.filter (G.Adj x) ∪ C.filter (fun y => G.Adj y x) = C.erase x := by
    ext y
    simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, hy⟩
      · exact ⟨ne_of_adj_tourn hG h, hy⟩
    · rintro ⟨hne, hy⟩
      rcases adj_or_rev_tourn hG hne.symm with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
  rw [← card_union_of_disjoint hd, hu, card_erase_of_mem hx]

private lemma twice_sum_out {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament) (C : Finset V) :
    2 * (∑ x ∈ C, #{y ∈ C | G.Adj x y}) = C.card * (C.card - 1) := by
  have hs : ∑ x ∈ C, #{y ∈ C | G.Adj x y} = ∑ x ∈ C, #{y ∈ C | G.Adj y x} := by
    simp only [card_filter]
    exact Finset.sum_comm
  have ht : ∑ x ∈ C, (#{y ∈ C | G.Adj x y} + #{y ∈ C | G.Adj y x}) =
      C.card * (C.card - 1) := by
    rw [sum_congr rfl (fun _ hx => degree_on_add hG hx), sum_const, smul_eq_mul]
  rw [sum_add_distrib, ← hs, ← two_mul] at ht
  exact ht

private def InTriangle {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (n : ℕ) (C : Finset V) : Prop :=
  C.card = 3 ∧
  (∀ x ∈ C, #{y ∈ C | G.Adj x y} = 1 ∧ #{y | G.Adj y x} = n - 4) ∧
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, G.Adj z x ↔ G.Adj z y

private lemma triangle_vertices {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {C : Finset V} (hc : C.card = 3)
    (hd : ∀ x ∈ C, #{y ∈ C | G.Adj x y} = 1) {x : V} (hx : x ∈ C) :
    ∃ y ∈ C, ∃ z ∈ C, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ C = {x, y, z} := by
  classical
  obtain ⟨y, hyset⟩ := card_eq_one.mp (hd x hx)
  have hy : y ∈ C ∧ G.Adj x y := mem_filter.mp (hyset ▸ mem_singleton_self y)
  have hxy := ne_of_adj_tourn hG hy.2
  have hzcard : ((C.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy.1⟩), card_erase_of_mem hx, hc]
  obtain ⟨z, hzset⟩ := card_eq_one.mp hzcard
  have hz : z ∈ (C.erase x).erase y := hzset ▸ mem_singleton_self z
  simp only [mem_erase] at hz
  have hC : C = {x, y, z} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hw
      by_cases hwx : w = x
      · exact Or.inl hwx
      by_cases hwy : w = y
      · exact Or.inr (Or.inl hwy)
      have hw' : w ∈ (C.erase x).erase y :=
        mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, hw⟩⟩
      exact Or.inr (Or.inr (mem_singleton.mp (hzset.symm ▸ hw')))
    · rintro (rfl | rfl | rfl)
      · exact hx
      · exact hy.1
      · exact hz.2.2
  have hzx : G.Adj z x := by
    apply (hG.2 z x hz.2.1).mpr
    intro h
    exact hz.1 (mem_singleton.mp (hyset ▸ mem_filter.mpr ⟨hz.2.2, h⟩))
  obtain ⟨w, hw⟩ := card_pos.mp (by rw [hd y hy.1]; decide :
    0 < #{u ∈ C | G.Adj y u})
  rw [mem_filter, hC] at hw
  rcases (show w = x ∨ w = y ∨ w = z by simpa using hw.1) with he | he | he
  · exact (not_adj_rev_tourn hG hy.2 (he ▸ hw.2)).elim
  · exact (hG.1 y (he ▸ hw.2)).elim
  · exact ⟨y, hy.1, z, hz.2.2, hy.2, he ▸ hw.2, hzx, hC⟩

private lemma inTriangle_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {n : ℕ} {C B : Finset V} (hc : InTriangle G n C) (hb : InTriangle G n B) (hne : C ≠ B) :
    Disjoint C B := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hxb
  obtain ⟨y, hy, z, hz, hxy, hyz, hzx, hC⟩ :=
    triangle_vertices hG hc.1 (fun a ha => (hc.2.1 a ha).1) hx
  by_cases hyb : y ∈ B <;> by_cases hzb : z ∈ B
  · apply hne
    refine eq_of_subset_of_card_le ?_ (by rw [hc.1, hb.1])
    rw [hC]
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · exact not_adj_rev_tourn hG hyz ((hb.2.2 x hxb y hyb z hzb).mp hzx)
  · have hn : ¬ G.Adj y x := not_adj_rev_tourn hG hxy
    exact hn ((hb.2.2 z hzb x hxb y hyb).mp hyz)
  · obtain ⟨w, hw⟩ : (B \ C).Nonempty := by
      apply sdiff_nonempty.mpr
      intro hsub
      exact hne ((eq_of_subset_of_card_le hsub (by rw [hc.1, hb.1])).symm)
    rw [mem_sdiff] at hw
    have hyw : G.Adj w y := by
      have hyx := not_adj_rev_tourn hG hxy
      exact (hG.2 w y (fun e => hyb (e ▸ hw.1))).mpr
        (fun h => hyx ((hb.2.2 w hw.1 x hxb y hyb).mp h))
    have hzw := (hb.2.2 x hxb w hw.1 z hzb).mp hzx
    exact not_adj_rev_tourn hG hzw ((hc.2.2 y hy z hz w hw.2).mp hyw)

private lemma high_out_card {n : ℕ} (hn : 11 ≤ n) (hn' : n ≤ 14)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{y | G.Adj x y} + 4) :
    #{x : V | n + 1 ≤ #{y | G.Adj x y}} ≤ 13 := by
  classical
  let H : Finset V := univ.filter (fun x => n + 1 ≤ #{y | G.Adj x y})
  have hsum : ∑ x : V, (n - 4 + if x ∈ H then 5 else 0) ≤ ∑ x : V, #{y | G.Adj x y} := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ H
    · have h := (mem_filter.mp hx).2
      rw [if_pos hx]
      omega
    · rw [if_neg hx]
      have := hb x
      omega
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul] at hsum
  have ht := twice_sum_out hG (univ : Finset V)
  change 2 * (∑ x : V, #{y | G.Adj x y}) = _ at ht
  rw [card_univ, hV] at ht
  change H.card ≤ 13
  rw [hV] at hsum
  interval_cases n <;> omega

/-- The deletion set meets every specified triangle except possibly a triangle
outside the root that has an arc into it. -/
private lemma avoid_inTriangles {n : ℕ} (hn : 11 ≤ n) (hn' : n ≤ 14)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{y | G.Adj x y} + 4) :
    ∃ (x : V) (Z : Finset V), n - 1 ≤ #{y | G.Adj x y} ∧ x ∉ Z ∧ Z.card ≤ 3 ∧
      ∀ C, InTriangle G n C → Disjoint C Z → x ∉ C ∧ ∃ y ∈ C, G.Adj y x := by
  classical
  let B : Finset (Finset V) := univ.filter (InTriangle G n)
  have hB : ∀ C, C ∈ B ↔ InTriangle G n C := by intro C; simp [B]
  have hdisj : ∀ C ∈ B, ∀ C' ∈ B, C ≠ C' → Disjoint C C' :=
    fun C hc C' hc' hne => inTriangle_disjoint hG ((hB C).mp hc) ((hB C').mp hc') hne
  have hhigh : ∀ C ∈ B, ∀ x ∈ C, n + 1 ≤ #{y | G.Adj x y} := by
    intro C hc x hx
    have he := ((hB C).mp hc).2.1 x hx
    have ht := out_add_in hG x
    rw [hV] at ht
    omega
  have hbound : B.card ≤ 4 := by
    have hsub : B.biUnion (fun C => C) ⊆ univ.filter (fun x => n + 1 ≤ #{y | G.Adj x y}) := by
      intro x hx
      obtain ⟨C, hc, hxc⟩ := mem_biUnion.mp hx
      exact mem_filter.mpr ⟨mem_univ _, hhigh C hc x hxc⟩
    have hle := (card_le_card hsub).trans (high_out_card hn hn' hV hG hb)
    rw [card_biUnion (fun C hc C' hc' hne => hdisj C hc C' hc' hne),
      sum_congr rfl (fun C hc => ((hB C).mp hc).1), sum_const, smul_eq_mul] at hle
    omega
  rcases B.eq_empty_or_nonempty with hempty | ⟨C₀, hC₀⟩
  · obtain ⟨x, hx⟩ := exists_out_ge (by omega) hG hV
    refine ⟨x, ∅, hx, by simp, by simp, fun C hc _ => ?_⟩
    simpa [hempty] using (hB C).mpr hc
  have hnC : ∀ C ∈ B, C.Nonempty := fun C hc =>
    card_pos.mp (by rw [((hB C).mp hc).1]; decide)
  have hroot : ∃ (x : V) (A : Finset (Finset V)), n - 1 ≤ #{y | G.Adj x y} ∧ A ⊆ B ∧
      A.card ≤ 3 ∧ ∀ C ∈ B, C ∉ A → x ∉ C ∧ ∃ y ∈ C, G.Adj y x := by
    by_cases h3 : B.card ≤ 3
    · obtain ⟨x, hx⟩ := hnC C₀ hC₀
      exact ⟨x, B, by have := hhigh C₀ hC₀ x hx; omega, Subset.rfl, h3, fun C hC h => (h hC).elim⟩
    obtain ⟨C, hC, E, hE, hne⟩ := one_lt_card.mp (show 1 < B.card by omega)
    obtain ⟨x, hx⟩ := hnC C hC
    obtain ⟨y, hy⟩ := hnC E hE
    have hd := hdisj C hC E hE hne
    have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hd hx (e ▸ hy)
    rcases adj_or_rev_tourn hG hxy with h | h
    · refine ⟨y, B.erase C, by have := hhigh E hE y hy; omega, erase_subset _ _,
        by rw [card_erase_of_mem hC]; omega, fun F hF hnF => ?_⟩
      have he : F = C := by
        by_contra hn
        exact hnF (mem_erase.mpr ⟨hn, hF⟩)
      subst F
      exact ⟨fun hy' => Finset.disjoint_left.mp hd hy' hy, x, hx, h⟩
    · refine ⟨x, B.erase E, by have := hhigh C hC x hx; omega, erase_subset _ _,
        by rw [card_erase_of_mem hE]; omega, fun F hF hnF => ?_⟩
      have he : F = E := by
        by_contra hn
        exact hnF (mem_erase.mpr ⟨hn, hF⟩)
      subst F
      exact ⟨Finset.disjoint_left.mp hd hx, y, hy, h⟩
  obtain ⟨x, A, hx, hAB, hAc, hA⟩ := hroot
  have hpick : ∀ C : A, ∃ z : V, z ∈ C.1 ∧ z ≠ x := by
    intro C
    have h := ((hB C.1).mp (hAB C.2)).1
    have hpos : 0 < (C.1.erase x).card := by
      by_cases hxC : x ∈ C.1
      · rw [card_erase_of_mem hxC, h]; decide
      · rw [erase_eq_of_notMem hxC, h]; decide
    obtain ⟨z, hz⟩ := card_pos.mp hpos
    exact ⟨z, mem_of_mem_erase hz, ne_of_mem_erase hz⟩
  choose z hz using hpick
  let Z : Finset V := univ.image z
  have hZc : Z.card ≤ 3 := by
    have h := card_image_le (s := (univ : Finset A)) (f := z)
    rw [card_univ, Fintype.card_coe] at h
    exact h.trans hAc
  refine ⟨x, Z, hx, ?_, hZc, ?_⟩
  · intro hxz
    obtain ⟨C, _, hCx⟩ := mem_image.mp hxz
    exact (hz C).2 hCx
  · intro C hc hd
    apply hA C ((hB C).mpr hc)
    intro hCA
    let c : A := ⟨C, hCA⟩
    exact Finset.disjoint_left.mp hd (hz c).1 (mem_image_of_mem z (mem_univ c))

private lemma card_filter_coe {α : Type} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    #{x : S | p x.1} = #{x ∈ S | p x} := by
  let e : S ↪ α := Function.Embedding.subtype _
  rw [← card_map e]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, e, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · exact fun ⟨hx, hpx⟩ => ⟨⟨x, hx⟩, hpx, rfl⟩

private lemma embed_core_avoiding {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{y | G.Adj x y} + 4 ∧ n ≤ #{y | G.Adj y x} + 4)
    {A : Finset W} (hA : A.card + 6 ≤ n) (q : A)
    {Z : Finset V} (hZ : Z.card ≤ 3) {x : V} (hx : x ∉ Z) :
    ∃ f : A → V, Function.Injective f ∧ f q = x ∧ (∀ a, f a ∉ Z) ∧
      ∀ a b, D.Adj a.1 b.1 → G.Adj (f a) (f b) := by
  classical
  let U := Zᶜ
  let GU : Digraph U := ⟨fun a b => G.Adj a.1 b.1⟩
  let : DecidableRel GU.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.1 b.1))
  have hcut (p : V → Prop) [DecidablePred p] : #{y | p y} ≤ #{y : U | p y.1} + Z.card := by
    rw [card_filter_coe]
    have heq : (univ.filter p) \ Z = U.filter p := by
      ext y
      simp only [U, mem_sdiff, mem_filter, mem_univ, true_and, mem_compl]
      exact and_comm
    rw [← heq]
    change (univ.filter p).card ≤ ((univ.filter p) \ Z).card + Z.card
    have := le_card_sdiff Z (univ.filter p)
    omega
  have hdeg v : n - 7 ≤ #{y | GU.Adj v y} ∧ n - 7 ≤ #{y | GU.Adj y v} := by
    have ho := hcut (fun y => G.Adj v.1 y)
    have hi := hcut (fun y => G.Adj y v.1)
    have hv := hb v.1
    change n - 7 ≤ #{y : U | G.Adj v.1 y.1} ∧ n - 7 ≤ #{y : U | G.Adj y.1 v.1}
    omega
  obtain ⟨T, hT, hO⟩ := hD
  let DA : Digraph A := ⟨fun a b => D.Adj a.1 b.1⟩
  let : DecidableRel DA.Adj := fun a b => inferInstanceAs (Decidable (D.Adj a.1 b.1))
  have hTA : (T.induce (A : Set W)).IsAcyclic := hT.isAcyclic.induce _
  have hOA : DA.IsOrientation (T.induce (A : Set W)) :=
    ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
  have : Nonempty A := ⟨q⟩
  obtain ⟨DA', hle, hDA'⟩ := exists_orientedTree_of_acyclic DA hTA hOA
  obtain ⟨f, hf, hq⟩ := embeds_rooted_of_minDeg_ge A.card (card_pos.mpr ⟨q.1, q.2⟩)
    DA' (Fintype.card_coe A) hDA' q GU (fun a => hG.1 a.1) (n - 7) (by omega)
    hdeg ⟨x, mem_compl.mpr hx⟩
  exact ⟨fun a => (f a).1, fun _ _ h => hf (Subtype.ext h), congrArg Subtype.val hq,
    fun a => mem_compl.mp (f a).2, fun a b h => f.map_adj' (hle a b h)⟩

private lemma degree_split {V : Type} [Fintype V] [DecidableEq V]
    (I : Finset V) (p : V → Prop) [DecidablePred p] :
    #{y | p y} = #{y ∈ Iᶜ | p y} + #{y ∈ I | p y} := by
  classical
  have h := card_filter_add_card_filter_not (s := univ.filter p) (fun y => y ∉ I)
  rw [filter_filter, filter_filter] at h
  have hfree : (univ.filter fun y => p y ∧ y ∉ I) = Iᶜ.filter p := by
    ext y
    simp [and_comm]
  have hins : (univ.filter fun y => p y ∧ ¬ y ∉ I) = I.filter p := by
    ext y
    simp [and_comm]
  rw [hfree, hins] at h
  exact h.symm

private lemma inTriangle_of_small_in {n : ℕ}
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (hb : ∀ x : V, n ≤ #{y | G.Adj y x} + 4)
    {I B C : Finset V} (hI : I.card + 6 = n) (hB : B.card ≤ 4)
    (hCI : C ⊆ I) (hC : C.card = 3)
    (hsmall : ∀ x ∈ C, Iᶜ.filter (fun y => G.Adj y x) ⊆ B) :
    InTriangle G n C ∧ ∀ z ∈ I, z ∉ C → ∀ x ∈ C, G.Adj z x := by
  classical
  have hIC : 3 ≤ I.card := hC ▸ card_le_card hCI
  have hoI : ∀ x ∈ C, #{y ∈ I | G.Adj x y} ≤ 1 := by
    intro x hx
    have hf := card_le_card (hsmall x hx)
    have hs := degree_split I (fun y => G.Adj y x)
    have ht := degree_on_add hG (hCI hx)
    have hdeg := hb x
    omega
  have hoC : ∀ x ∈ C, #{y ∈ C | G.Adj x y} ≤ 1 := fun x hx =>
    (card_le_card (filter_subset_filter _ hCI)).trans (hoI x hx)
  have heC : ∀ x ∈ C, #{y ∈ C | G.Adj x y} = 1 := by
    have ht := twice_sum_out hG C
    rw [hC] at ht
    intro x hx
    by_contra hne
    have hl : ∑ x ∈ C, #{y ∈ C | G.Adj x y} < ∑ _x ∈ C, (1 : ℕ) :=
      sum_lt_sum hoC ⟨x, hx, lt_of_le_of_ne (hoC x hx) hne⟩
    rw [sum_const, smul_eq_mul, hC] at hl
    omega
  have heI : ∀ x ∈ C, I.filter (G.Adj x) = C.filter (G.Adj x) := by
    intro x hx
    exact (eq_of_subset_of_card_le (filter_subset_filter _ hCI)
      ((hoI x hx).trans (heC x hx).ge)).symm
  have hinc (x) (hx : x ∈ C) : #{y ∈ I | G.Adj y x} = I.card - 2 := by
    have ht := degree_on_add hG (hCI hx)
    rw [heI x hx, heC x hx] at ht
    omega
  have heB : ∀ x ∈ C, Iᶜ.filter (fun y => G.Adj y x) = B := by
    intro x hx
    apply eq_of_subset_of_card_le (hsmall x hx)
    have hs := degree_split I (fun y => G.Adj y x)
    have hd := hb x
    have hi := hinc x hx
    omega
  have hdom (z) (hzI : z ∈ I) (hz : z ∉ C) (a) (ha : a ∈ C) : G.Adj z a := by
    apply (hG.2 z a (fun h => hz (h ▸ ha))).mpr
    intro h
    have hm : z ∈ I.filter (G.Adj a) := mem_filter.mpr ⟨hzI, h⟩
    rw [heI a ha] at hm
    exact hz (mem_filter.mp hm).1
  refine ⟨⟨hC, fun x hx => ⟨heC x hx, ?_⟩, ?_⟩, hdom⟩
  · have hs := degree_split I (fun y => G.Adj y x)
    rw [heB x hx, hinc x hx] at hs
    have hd := hb x
    omega
  · intro x hx y hy z hz
    by_cases hzI : z ∈ I
    · exact iff_of_true (hdom z hzI hz x hx) (hdom z hzI hz y hy)
    · have hm (a) (ha : a ∈ C) : G.Adj z a ↔ z ∈ B := by
        rw [← heB a ha]
        simp [hzI]
      exact (hm x hx).trans (hm y hy).symm

-- The Hall matching construction follows R4.H2.R1.H1.R1.H2.R1.
private theorem six_embed_out {n : ℕ} (hn : 11 ≤ n) (hn' : n ≤ 14)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4)
    (L : Finset W) (hk : L.card = 6) (par : W → W)
    (hpar : ∀ l ∈ L, (D.Adj l (par l) ∨ D.Adj (par l) l) ∧ par l ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = par l)
    (q₀ : W) (hq₀ : q₀ ∉ L) (hJ1 : 1 ≤ #{l ∈ L | D.Adj q₀ l})
    (hJ : ∀ w, #{l ∈ L | D.Adj w l} ≤ #{l ∈ L | D.Adj q₀ l} ∧
      #{l ∈ L | D.Adj l w} ≤ #{l ∈ L | D.Adj q₀ l})
    (hJone : #{l ∈ L | D.Adj q₀ l} = 1 → #{l ∈ L | ∃ z, D.Adj z l} ≠ 4)
    (hJtwo : #{l ∈ L | D.Adj q₀ l} = 2 →
      #{l ∈ L | ∃ z, D.Adj z l} ≠ 4 ∨ ∀ w, #{l ∈ L | D.Adj l w} ≤ 1) :
    Embeds D G := by
  classical
  obtain ⟨J, hJdef⟩ : ∃ J, J = #{l ∈ L | D.Adj q₀ l} := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = #{l ∈ L | ∃ z, D.Adj z l} := ⟨_, rfl⟩
  rw [← hJdef] at hJ1 hJ hJone hJtwo
  rw [← hKdef] at hJone hJtwo
  let A := Lᶜ
  have hA : A.card + 6 = n := by
    have := card_add_card_compl L
    change L.card + A.card = Fintype.card W at this
    omega
  let q : A := ⟨q₀, mem_compl.mpr hq₀⟩
  obtain ⟨x, Z, hx, hxZ, hZc, hZ⟩ := avoid_inTriangles hn hn' hV hG (fun y => (hb y).1)
  obtain ⟨f, hfinj, hfq, hfZ, hfadj⟩ := embed_core_avoiding D hD G hG hb hA.le q hZc hxZ
  let Im := univ.image f
  let P := Imᶜ
  have hImc : Im.card + 6 = n := by
    simpa only [Im, card_image_of_injective _ hfinj, card_univ, Fintype.card_coe] using hA
  have hmemIm (a : A) : f a ∈ Im := mem_image_of_mem f (mem_univ _)
  have hmemP : ∀ y, y ∈ P ↔ ∀ a : A, f a ≠ y := by
    intro y
    simp [P, Im]
  have hImZ : Disjoint Im Z := Finset.disjoint_left.mpr fun y hy => by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hy
    exact hfZ a
  let pa : L → A := fun l => ⟨par l.1, mem_compl.mpr (hpar l.1 l.2).2.1⟩
  let t : L → Finset V := fun l =>
    if D.Adj (par l.1) l.1 then P.filter (fun y => G.Adj (f (pa l)) y)
    else P.filter (fun y => G.Adj y (f (pa l)))
  have hcardsub (s : Finset L) (p : W → Prop) [DecidablePred p]
      (hp : ∀ l ∈ s, p l.1) : s.card ≤ (L.filter p).card := by
    rw [← card_map (Function.Embedding.subtype (· ∈ L)) (s := s)]
    apply card_le_card
    intro w hw
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hw
    exact mem_filter.mpr ⟨l.2, hp l hl⟩
  have hHall (s : Finset L) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    have hsL : s.card ≤ 6 := by simpa [hk] using card_le_univ s
    by_cases hgood : ∃ l ∈ s, D.Adj q₀ l.1
    · obtain ⟨l, hls, hlo⟩ := hgood
      have hlp : par l.1 = q₀ := ((hpar l.1 l.2).2.2 q₀ (Or.inr hlo)).symm
      have hfl : f (pa l) = x := (congrArg f (Subtype.ext hlp : pa l = q)).trans hfq
      have ho : D.Adj (par l.1) l.1 := hlp ▸ hlo
      have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      have h1 := card_le_card (subset_biUnion_of_mem t hls)
      have h2 := degree_split Im (fun y => G.Adj (f (pa l)) y)
      have h3 := degree_on_add hG (hmemIm (pa l))
      rw [ht] at h1
      rw [hfl] at h1 h2 h3
      change #{y | G.Adj x y} = #{y ∈ P | G.Adj x y} + #{y ∈ Im | G.Adj x y} at h2
      omega
    · push Not at hgood
      by_contra hlt
      push Not at hlt
      let B := s.biUnion t
      change B.card < s.card at hlt
      let so := s.filter (fun l => D.Adj (par l.1) l.1)
      let si := s.filter (fun l => ¬ D.Adj (par l.1) l.1)
      have hsosi : so.card + si.card = s.card := card_filter_add_card_filter_not _
      let Ps := so.image (fun l => f (pa l))
      let Qs := si.image (fun l => f (pa l))
      have hPsIm : Ps ⊆ Im := by
        intro y hy
        obtain ⟨l, _, rfl⟩ := mem_image.mp hy
        exact hmemIm (pa l)
      have hQsIm : Qs ⊆ Im := by
        intro y hy
        obtain ⟨l, _, rfl⟩ := mem_image.mp hy
        exact hmemIm (pa l)
      have hsmallout : ∀ y ∈ Ps, P.filter (fun u => G.Adj y u) ⊆ B := by
        intro y hy
        obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hy
        have h := mem_filter.mp hl₁
        have ht : t l₁ = P.filter (fun y => G.Adj (f (pa l₁)) y) := if_pos h.2
        rw [← ht]
        exact subset_biUnion_of_mem t h.1
      have hsmallin : ∀ y ∈ Qs, P.filter (fun u => G.Adj u y) ⊆ B := by
        intro y hy
        obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hy
        have h := mem_filter.mp hl₁
        have ht : t l₁ = P.filter (fun u => G.Adj u (f (pa l₁))) := if_neg h.2
        rw [← ht]
        exact subset_biUnion_of_mem t h.1
      have hPin : ∀ y ∈ Ps, #{u ∈ Ps | G.Adj u y} + 3 ≤ B.card := by
        intro y hy
        have h1 := card_le_card (hsmallout y hy)
        have h2 := degree_split Im (fun u => G.Adj y u)
        change #{u | G.Adj y u} = #{u ∈ P | G.Adj y u} + #{u ∈ Im | G.Adj y u} at h2
        have h3 := degree_on_add hG (hPsIm hy)
        have h4 := card_le_card (filter_subset_filter (fun u => G.Adj u y) hPsIm)
        have h5 := (hb y).1
        omega
      have hQout : ∀ y ∈ Qs, #{u ∈ Qs | G.Adj y u} + 3 ≤ B.card := by
        intro y hy
        have h1 := card_le_card (hsmallin y hy)
        have h2 := degree_split Im (fun u => G.Adj u y)
        change #{u | G.Adj u y} = #{u ∈ P | G.Adj u y} + #{u ∈ Im | G.Adj u y} at h2
        have h3 := degree_on_add hG (hQsIm hy)
        have h4 := card_le_card (filter_subset_filter (fun u => G.Adj y u) hQsIm)
        have h5 := (hb y).2
        omega
      have hBc : 3 ≤ B.card := by
        by_cases ho : D.Adj (par l.1) l.1
        · have := hPin _ (mem_image_of_mem _ (mem_filter.mpr ⟨hl, ho⟩))
          omega
        · have := hQout _ (mem_image_of_mem _ (mem_filter.mpr ⟨hl, ho⟩))
          omega
      have hPc : Ps.card ≤ 2 * (B.card - 3) + 1 := dom_count hG _ _ (Or.inl fun y hy => by
        have := hPin y hy
        omega)
      have hQc : Qs.card ≤ 2 * (B.card - 3) + 1 := dom_count hG _ _ (Or.inr fun y hy => by
        have := hQout y hy
        omega)
      have hsoJ : so.card ≤ J * Ps.card := by
        apply card_le_mul_card_image
        intro y hy
        obtain ⟨l₁, _, rfl⟩ := mem_image.mp hy
        calc
          _ ≤ #{l ∈ L | D.Adj (par l₁.1) l} := hcardsub _ _ (fun l hl => by
            obtain ⟨hlo, heq⟩ := mem_filter.mp hl
            have he := congrArg Subtype.val (hfinj heq)
            change par l.1 = par l₁.1 at he
            rw [← he]
            exact (mem_filter.mp hlo).2)
          _ ≤ J := (hJ _).1
      have hsi_cap (j : ℕ) (hj : ∀ w, #{l ∈ L | D.Adj l w} ≤ j) :
          si.card ≤ j * Qs.card := by
        apply card_le_mul_card_image
        intro y hy
        obtain ⟨l₁, _, rfl⟩ := mem_image.mp hy
        calc
          _ ≤ #{l ∈ L | D.Adj l (par l₁.1)} := hcardsub _ _ (fun l hl => by
            obtain ⟨hli, heq⟩ := mem_filter.mp hl
            have he := congrArg Subtype.val (hfinj heq)
            change par l.1 = par l₁.1 at he
            rw [← he]
            exact (hpar l.1 l.2).1.resolve_right (mem_filter.mp hli).2)
          _ ≤ j := hj _
      have hsiJ := hsi_cap J (fun w => (hJ w).2)
      have hso2 : so.card + J ≤ K := by
        have e1 := card_filter_add_card_filter_not (s := L.filter (fun l => ∃ z, D.Adj z l))
          (fun l => D.Adj q₀ l)
        rw [filter_filter, filter_filter] at e1
        have e2 : L.filter (fun l => (∃ z, D.Adj z l) ∧ D.Adj q₀ l) =
            L.filter (fun l => D.Adj q₀ l) := by
          apply filter_congr
          intro l _
          exact ⟨fun h => h.2, fun h => ⟨⟨q₀, h⟩, h⟩⟩
        rw [e2, ← hJdef, ← hKdef] at e1
        have e3 := hcardsub so (fun l => (∃ z, D.Adj z l) ∧ ¬ D.Adj q₀ l) (fun l hl =>
          let h := mem_filter.mp hl
          ⟨⟨_, h.2⟩, hgood l h.1⟩)
        omega
      have hsi2 : si.card + K ≤ 6 := by
        have e1 := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
        rw [← hKdef, hk] at e1
        have e3 := hcardsub si (fun l => ¬ ∃ z, D.Adj z l) (fun l hl => by
          rintro ⟨z, hz⟩
          have he := (hpar l.1 l.2).2.2 z (Or.inr hz)
          rw [he] at hz
          exact (mem_filter.mp hl).2 hz)
        omega
      rcases (show J = 1 ∨ J = 2 ∨ 3 ≤ J by omega) with he | he | he
      · have hk4 := hJone he
        rw [he, one_mul] at hsoJ hsiJ
        rw [he] at hso2
        have hQ3 : Qs.card = 3 := by omega
        have hB4 : B.card ≤ 4 := by omega
        have ⟨htri, hdom⟩ :=
          inTriangle_of_small_in hG (fun y => (hb y).2) hImc hB4 hQsIm hQ3 hsmallin
        have ⟨hnx, y, hy, hyx⟩ := hZ Qs htri (hImZ.mono_left hQsIm)
        have hxIm : x ∈ Im := hfq ▸ hmemIm q
        exact not_adj_rev_tourn hG hyx (hdom x hxIm hnx y hy)
      · have hcase := hJtwo he
        rw [he] at hsoJ hsiJ hso2
        rcases hcase with hk4 | hi1
        · omega
        · have := hsi_cap 1 hi1
          omega
      · omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hg (l : L) : g l ∈ P ∧
      (D.Adj (par l.1) l.1 → G.Adj (f (pa l)) (g l)) ∧
      (¬ D.Adj (par l.1) l.1 → G.Adj (g l) (f (pa l))) := by
    have h := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1
    · have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      rw [ht] at h
      exact ⟨(mem_filter.mp h).1, fun _ => (mem_filter.mp h).2, fun hn => (hn ho).elim⟩
    · have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
      rw [ht] at h
      exact ⟨(mem_filter.mp h).1, fun h' => (ho h').elim, fun _ => (mem_filter.mp h).2⟩
  obtain ⟨T, _, hO⟩ := hD
  let F : W → V := fun w => if hw : w ∈ L then g ⟨w, hw⟩ else f ⟨w, mem_compl.mpr hw⟩
  refine ⟨⟨F, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩
  · by_cases hu : u ∈ L
    · have hv : v = par u := (hpar u hu).2.2 v (Or.inl huv)
      have hvL : v ∉ L := hv ▸ (hpar u hu).2.1
      have hno : ¬ D.Adj (par u) u := by
        rw [← hv]
        exact (hO.2 u v (hO.1 u v huv)).mp huv
      have hpa : (⟨v, mem_compl.mpr hvL⟩ : A) = pa ⟨u, hu⟩ := Subtype.ext hv
      simp only [F, hu, hvL, dif_pos, dif_neg, not_false_eq_true]
      rw [hpa]
      exact (hg ⟨u, hu⟩).2.2 hno
    · by_cases hv : v ∈ L
      · have hu' : u = par v := (hpar v hv).2.2 u (Or.inr huv)
        have hpa : (⟨u, mem_compl.mpr hu⟩ : A) = pa ⟨v, hv⟩ := Subtype.ext hu'
        simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true]
        rw [hpa]
        exact (hg ⟨v, hv⟩).2.1 (hu' ▸ huv)
      · simp only [F, hu, hv, dif_neg, not_false_eq_true]
        exact hfadj ⟨u, mem_compl.mpr hu⟩ ⟨v, mem_compl.mpr hv⟩ huv
  · change F u = F v at huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · simp only [F, hu, hv, dif_pos] at huv
      exact congrArg Subtype.val (hg_inj huv)
    · exfalso
      simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hg ⟨u, hu⟩).1 ⟨v, mem_compl.mpr hv⟩ huv.symm
    · exfalso
      simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hg ⟨v, hv⟩).1 ⟨u, mem_compl.mpr hu⟩ huv
    · simp only [F, hu, hv, dif_neg, not_false_eq_true] at huv
      exact congrArg Subtype.val (hfinj huv)

private theorem six_embed {n : ℕ} (hn : 11 ≤ n) (hn' : n ≤ 14)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4)
    (hk : #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} = 6) :
    Embeds D G := by
  classical
  let L : Finset W := univ.filter (fun w => #{z | D.Adj w z ∨ D.Adj z w} = 1)
  have hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1 := fun w => by simp [L]
  have hleaf : ∀ l ∈ L, ∃ p, (D.Adj l p ∨ D.Adj p l) ∧ p ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = p := by
    intro l hl
    have hl' := (hL l).mp hl
    obtain ⟨p, hp⟩ := card_eq_one.mp hl'
    have hmp : p ∈ ({z | D.Adj l z ∨ D.Adj z l} : Finset W) := hp ▸ mem_singleton_self p
    have hadj := (mem_filter.mp hmp).2
    refine ⟨p, hadj, fun hpL => leaf_nbr_not_leaf D hD (by omega) l p hl' hadj ((hL p).mp hpL), ?_⟩
    intro z hz
    exact mem_singleton.mp (hp ▸ mem_filter.mpr ⟨mem_univ _, hz⟩)
  choose! par hpar using hleaf
  obtain ⟨T, hT, hO⟩ := id hD
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
  let D' : Digraph W := ⟨fun u v => D.Adj v u⟩
  let G' : Digraph V := ⟨fun u v => G.Adj v u⟩
  let : DecidableRel D'.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have hD' : IsOrientedTree D' :=
    ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
  have hG' : G'.IsTournament := ⟨hG.1, fun u v huv => hG.2 v u huv.symm⟩
  have hpar' : ∀ l ∈ L, (D'.Adj l (par l) ∨ D'.Adj (par l) l) ∧ par l ∉ L ∧
      ∀ z, (D'.Adj l z ∨ D'.Adj z l) → z = par l :=
    fun l hl => ⟨(hpar l hl).1.symm, (hpar l hl).2.1, fun z hz => (hpar l hl).2.2 z hz.symm⟩
  have hb' : ∀ x : V, n ≤ #{u | G'.Adj x u} + 4 ∧ n ≤ #{u | G'.Adj u x} + 4 :=
    fun x => ⟨(hb x).2, (hb x).1⟩
  have hLc : L.card = 6 := hk
  obtain ⟨l₀, _⟩ : L.Nonempty := card_pos.mp (by omega)
  have : Nonempty W := ⟨l₀⟩
  obtain ⟨w₀, _, hw₀⟩ := exists_max_image (univ : Finset W) (fun w => #{l ∈ L | D.Adj w l}) univ_nonempty
  obtain ⟨w₁, _, hw₁⟩ := exists_max_image (univ : Finset W) (fun w => #{l ∈ L | D.Adj l w}) univ_nonempty
  let J₀ := #{l ∈ L | D.Adj w₀ l}
  let J₁ := #{l ∈ L | D.Adj l w₁}
  let K₀ := #{l ∈ L | ∃ z, D.Adj z l}
  let K₁ := #{l ∈ L | ∃ z, D.Adj l z}
  have hK : K₀ + K₁ = 6 := by
    have he := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
    have htypes : L.filter (fun l => ¬ ∃ z, D.Adj z l) = L.filter (fun l => ∃ z, D.Adj l z) := by
      apply filter_congr
      intro l hl
      constructor
      · intro h
        rcases (hpar l hl).1 with hin | hout
        · exact ⟨_, hin⟩
        · exact (h ⟨_, hout⟩).elim
      · rintro ⟨z, hz⟩ ⟨y, hy⟩
        rw [(hpar l hl).2.2 z (Or.inl hz)] at hz
        rw [(hpar l hl).2.2 y (Or.inr hy)] at hy
        exact hnotboth _ _ hz hy
    rw [htypes, hLc] at he
    exact he
  have hpos_out : 0 < K₀ → 1 ≤ J₀ := by
    intro h
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | ∃ z, D.Adj z l} from h)
    obtain ⟨hl, w, hw⟩ := mem_filter.mp hl
    exact (card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hw⟩⟩).trans_le (hw₀ w (mem_univ _))
  have hpos_in : 0 < K₁ → 1 ≤ J₁ := by
    intro h
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | ∃ z, D.Adj l z} from h)
    obtain ⟨hl, w, hw⟩ := mem_filter.mp hl
    exact (card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hw⟩⟩).trans_le (hw₁ w (mem_univ _))
  have hnotL_out (hp : 1 ≤ J₀) : w₀ ∉ L := by
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | D.Adj w₀ l} from hp)
    obtain ⟨hl, hw⟩ := mem_filter.mp hl
    have h := (hpar l hl).2.2 w₀ (Or.inr hw)
    rw [h]
    exact (hpar l hl).2.1
  have hnotL_in (hp : 1 ≤ J₁) : w₁ ∉ L := by
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | D.Adj l w₁} from hp)
    obtain ⟨hl, hw⟩ := mem_filter.mp hl
    have h := (hpar l hl).2.2 w₁ (Or.inl hw)
    rw [h]
    exact (hpar l hl).2.1
  have hpos : 1 ≤ J₀ ∨ 1 ≤ J₁ := by
    by_cases h : 0 < K₀
    · exact Or.inl (hpos_out h)
    · exact Or.inr (hpos_in (by omega))
  have hc : (J₁ ≤ J₀ ∧ (K₀ ≠ 4 ∨ J₁ < J₀)) ∨ (J₀ ≤ J₁ ∧ (K₁ ≠ 4 ∨ J₀ < J₁)) := by
    omega
  rcases hc with ⟨hle, hk₀ | hlt⟩ | ⟨hle, hk₁ | hlt⟩
  · have hp : 1 ≤ J₀ := by omega
    exact six_embed_out hn hn' D hW hD G hV hG hb L hLc par hpar w₀ (hnotL_out hp) hp
      (fun w => ⟨hw₀ w (mem_univ _), (hw₁ w (mem_univ _)).trans hle⟩)
      (fun _ => hk₀) (fun _ => Or.inl hk₀)
  · have hp : 1 ≤ J₀ := by omega
    refine six_embed_out hn hn' D hW hD G hV hG hb L hLc par hpar w₀ (hnotL_out hp) hp
      (fun w => ⟨hw₀ w (mem_univ _), (hw₁ w (mem_univ _)).trans hle⟩) ?_ ?_
    · change J₀ = 1 → K₀ ≠ 4
      intro hj hk₀
      have := hpos_in (by omega : 0 < K₁)
      omega
    · intro hj
      change J₀ = 2 at hj
      exact Or.inr fun w => (hw₁ w (mem_univ _)).trans (by omega : J₁ ≤ 1)
  · have hp : 1 ≤ J₁ := by omega
    exact embeds_rev (six_embed_out hn hn' D' hW hD' G' hV hG' hb' L hLc par hpar' w₁
      (hnotL_in hp) hp (fun w => ⟨hw₁ w (mem_univ _), (hw₀ w (mem_univ _)).trans hle⟩)
      (fun _ => hk₁) (fun _ => Or.inl hk₁))
  · have hp : 1 ≤ J₁ := by omega
    refine embeds_rev (six_embed_out hn hn' D' hW hD' G' hV hG' hb' L hLc par hpar' w₁
      (hnotL_in hp) hp (fun w => ⟨hw₁ w (mem_univ _), (hw₀ w (mem_univ _)).trans hle⟩) ?_ ?_)
    · change J₁ = 1 → K₁ ≠ 4
      intro hj hk₁
      have := hpos_out (by omega : 0 < K₀)
      omega
    · intro hj
      change J₁ = 2 at hj
      exact Or.inr fun w => (hw₀ w (mem_univ _)).trans (by omega : J₀ ≤ 1)

end ProofWork.SumnerSixLeaves

open ProofWork.SumnerSixLeaves in
theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro n _ _ W _ _ D _ hW hD hL hn hn' V _ _ G _ hV hG _ _ _ hb _
  refine six_embed hn hn' D hW hD G hV hG (fun x => ⟨(hb x).1, ?_⟩) hL
  have hsum := OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.out_add_in hG x
  rw [hV] at hsum
  have := (hb x).2
  omega
