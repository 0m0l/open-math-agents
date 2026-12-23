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


private lemma card_filter_coe {α : Type} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    #{x : S | p x.1} = #{x ∈ S | p x} := by
  rw [univ_eq_attach, filter_attach, card_map, card_attach]

private lemma degree_on_add {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {C : Finset V} {x : V} (hx : x ∈ C) :
    #{y ∈ C | G.Adj x y} + #{y ∈ C | G.Adj y x} = C.card - 1 := by
  have := out_add_in (isTournament_induce hG C) ⟨x, hx⟩
  rwa [card_filter_coe, card_filter_coe C (G.Adj · x), Fintype.card_coe] at this

private lemma twice_sum_out {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament) (C : Finset V) :
    2 * (∑ x ∈ C, #{y ∈ C | G.Adj x y}) = C.card * (C.card - 1) := by
  rw [two_mul]
  nth_rw 2 [show ∑ x ∈ C, #{y ∈ C | G.Adj x y} = ∑ x ∈ C, #{y ∈ C | G.Adj y x} by
    simp only [card_filter]; exact sum_comm]
  rw [← sum_add_distrib, sum_const_nat fun _ => degree_on_add hG]

private def InTriangle {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (n : ℕ) (C : Finset V) : Prop :=
  C.card = 3 ∧
  (∀ x ∈ C, #{y ∈ C | G.Adj x y} = 1 ∧ #{y | G.Adj y x} = n - 4) ∧
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∉ C, G.Adj z x ↔ G.Adj z y

/-- Two triangles meeting at `x`, with `v ∈ C \ B` beaten by `w ∈ B \ C`, are impossible. -/
private lemma tri_aux {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {n : ℕ} {C B : Finset V} (hc : InTriangle G n C) (hb : InTriangle G n B)
    {x v w : V} (hx : x ∈ C) (hxb : x ∈ B) (hv : v ∈ C) (hvb : v ∉ B) (hw : w ∈ B)
    (hwc : w ∉ C) (hwv : G.Adj w v) : False := by
  have hvx : ¬ G.Adj v x := fun h => not_adj_rev_tourn hG hwv ((hb.2.2 x hxb w hw v hvb).mp h)
  obtain ⟨c, hc'⟩ := card_pos.mp (by rw [(hc.2.1 v hv).1]; exact one_pos :
    0 < #{y ∈ C | G.Adj v y})
  obtain ⟨hcC, hvc⟩ := mem_filter.mp hc'
  have hcb : c ∉ B := fun h => hvx ((hb.2.2 c h x hxb v hvb).mp hvc)
  have hcx : ¬ G.Adj c x := fun h => not_adj_rev_tourn hG ((hc.2.2 v hv c hcC w hwc).mp hwv)
    ((hb.2.2 x hxb w hw c hcb).mp h)
  exact ne_of_adj_tourn hG hvc (card_le_one.mp (hc.2.1 x hx).1.le v
    (mem_filter.2 ⟨hv, (adj_or_rev_tourn hG fun h : x = v => hvb (h ▸ hxb)).resolve_right hvx⟩) c
    (mem_filter.2 ⟨hcC, (adj_or_rev_tourn hG fun h : x = c => hcb (h ▸ hxb)).resolve_right hcx⟩))

private lemma inTriangle_disjoint {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {n : ℕ} {C B : Finset V} (hc : InTriangle G n C) (hb : InTriangle G n B) (hne : C ≠ B) :
    Disjoint C B := by
  refine Finset.disjoint_left.mpr fun x hx hxb => ?_
  obtain ⟨v, hv, hvb⟩ := not_subset.mp fun h => hne (eq_of_subset_of_card_le h (by rw [hc.1, hb.1]))
  obtain ⟨w, hw, hwc⟩ := not_subset.mp fun h => hne (eq_of_subset_of_card_le h (by rw [hc.1, hb.1])).symm
  rcases adj_or_rev_tourn hG (fun h : w = v => hwc (h ▸ hv)) with h | h
  · exact tri_aux hG hc hb hx hxb hv hvb hw hwc h
  · exact tri_aux hG hb hc hxb hx hw hwc hv hvb h

private lemma high_out_card {n : ℕ} (hn : 11 ≤ n) (hn' : n ≤ 14)
    {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{y | G.Adj x y} + 4) (H : Finset V)
    (hH : ∀ x ∈ H, n + 1 ≤ #{y | G.Adj x y}) : H.card ≤ 13 := by
  have h1 := card_nsmul_le_sum H _ _ hH
  have h2 := card_nsmul_le_sum Hᶜ (fun x => #{y | G.Adj x y}) (n - 4) fun x _ => by
    have := hb x; omega
  have h3 := twice_sum_out hG univ
  rw [← sum_add_sum_compl H, card_univ, hV] at h3
  have h4 := card_add_card_compl H
  rw [smul_eq_mul] at h1 h2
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
    omega
  have hbound : B.card ≤ 4 := by
    have hle := high_out_card hn hn' hV hG hb (B.biUnion fun C => C) fun x hx =>
      (mem_biUnion.mp hx).elim fun C ⟨hc, hxc⟩ => hhigh C hc x hxc
    rw [card_biUnion hdisj, sum_const_nat fun C hc => ((hB C).mp hc).1] at hle
    omega
  have hroot : ∃ (x : V) (A : Finset (Finset V)), n - 1 ≤ #{y | G.Adj x y} ∧ A ⊆ B ∧
      A.card ≤ 3 ∧ ∀ C ∈ B, C ∉ A → x ∉ C ∧ ∃ y ∈ C, G.Adj y x := by
    by_cases h3 : B.card ≤ 3
    · obtain ⟨x, hx⟩ := exists_out_ge (by omega) hG hV
      exact ⟨x, B, hx, Subset.rfl, h3, fun C hC h => (h hC).elim⟩
    obtain ⟨C, hC, E, hE, hne⟩ := one_lt_card.mp (show 1 < B.card by omega)
    obtain ⟨x, hx⟩ : C.Nonempty := card_pos.mp (by rw [((hB C).mp hC).1]; decide)
    obtain ⟨y, hy⟩ : E.Nonempty := card_pos.mp (by rw [((hB E).mp hE).1]; decide)
    have hd := hdisj C hC E hE hne
    obtain ⟨F, hF, r, hr, hrF, s, hs, hsr⟩ : ∃ F ∈ B, ∃ r, n - 1 ≤ #{y | G.Adj r y} ∧ r ∉ F ∧
        ∃ s ∈ F, G.Adj s r := by
      rcases adj_or_rev_tourn hG (fun e : x = y => Finset.disjoint_left.mp hd hx (e ▸ hy)) with h | h
      · exact ⟨C, hC, y, by have := hhigh E hE y hy; omega,
          fun h' => Finset.disjoint_left.mp hd h' hy, x, hx, h⟩
      · exact ⟨E, hE, x, by have := hhigh C hC x hx; omega, Finset.disjoint_left.mp hd hx, y, hy, h⟩
    refine ⟨r, B.erase F, hr, erase_subset _ _, by rw [card_erase_of_mem hF]; omega,
      fun F' hF' hnF => ?_⟩
    obtain rfl : F' = F := by_contra fun hn => hnF (mem_erase.mpr ⟨hn, hF'⟩)
    exact ⟨hrF, s, hs, hsr⟩
  obtain ⟨x, A, hx, hAB, hAc, hA⟩ := hroot
  have : Nonempty V := ⟨x⟩
  choose! z hz using fun C (hC : C ∈ A) =>
    exists_mem_ne (by rw [((hB C).mp (hAB hC)).1]; decide) x
  refine ⟨x, A.image z, hx, fun h => ?_, card_image_le.trans hAc, fun C hc hd =>
    hA C ((hB C).mpr hc) fun hCA => Finset.disjoint_left.mp hd (hz C hCA).1 (mem_image_of_mem z hCA)⟩
  obtain ⟨C, hC, e⟩ := mem_image.mp h
  exact (hz C hC).2 e

private lemma degree_split {V : Type} [Fintype V] [DecidableEq V]
    (I : Finset V) (p : V → Prop) [DecidablePred p] :
    #{y | p y} = #{y ∈ I | p y} + #{y ∈ Iᶜ | p y} := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl]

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
  have heC := (sum_eq_sum_iff_of_le fun x hx =>
    (card_le_card (filter_subset_filter _ hCI)).trans (hoI x hx)).1 (by
      have := twice_sum_out hG C
      rw [hC] at this
      rw [sum_const, hC, smul_eq_mul]
      omega)
  have heI : ∀ x ∈ C, I.filter (G.Adj x) = C.filter (G.Adj x) := fun x hx =>
    (eq_of_subset_of_card_le (filter_subset_filter _ hCI) ((hoI x hx).trans (heC x hx).ge)).symm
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
  have hdom (z) (hzI : z ∈ I) (hz : z ∉ C) (a) (ha : a ∈ C) : G.Adj z a :=
    (hG.2 z a (fun h => hz (h ▸ ha))).mpr fun h =>
      hz (mem_filter.mp (heI a ha ▸ mem_filter.mpr ⟨hzI, h⟩)).1
  refine ⟨⟨hC, fun x hx => ⟨heC x hx, ?_⟩, fun x hx y hy z hz => ?_⟩, hdom⟩
  · have hs := degree_split I (fun y => G.Adj y x)
    rw [heB x hx, hinc x hx] at hs
    have hd := hb x
    omega
  · by_cases hzI : z ∈ I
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
    (q₀ : W) (J K j : ℕ) (hJdef : #{l ∈ L | D.Adj q₀ l} = J)
    (hKdef : #{l ∈ L | ∃ z, D.Adj z l} = K) (hJ : ∀ w, #{l ∈ L | D.Adj w l} ≤ J)
    (hj : ∀ w, #{l ∈ L | D.Adj l w} ≤ j) (hjJ : j ≤ J) (h : K ≠ 4 ∨ j < J) :
    Embeds D G := by
  classical
  obtain ⟨l₀, hl₀⟩ := card_pos.mp (by omega : 0 < L.card)
  have hJ1 : 1 ≤ J := (hpar l₀ hl₀).1.elim
    (fun h => ((hj (par l₀)).trans hjJ).trans' (card_pos.2 ⟨l₀, mem_filter.2 ⟨hl₀, h⟩⟩))
    fun h => (hJ (par l₀)).trans' (card_pos.2 ⟨l₀, mem_filter.2 ⟨hl₀, h⟩⟩)
  obtain ⟨l₁, hl₁⟩ := card_pos.mp (by omega : 0 < #{l ∈ L | D.Adj q₀ l})
  obtain ⟨hl₁L, hq₁⟩ := mem_filter.mp hl₁
  have hq₀ : q₀ = par l₁ := (hpar l₁ hl₁L).2.2 q₀ (Or.inr hq₁)
  let A := Lᶜ
  have hA : A.card + 6 = n := by show #Lᶜ + 6 = n; rw [card_compl]; omega
  let q : A := ⟨q₀, mem_compl.mpr (hq₀ ▸ (hpar l₁ hl₁L).2.1)⟩
  obtain ⟨x, Z, hx, hxZ, hZc, hZ⟩ := avoid_inTriangles hn hn' hV hG (fun y => (hb y).1)
  obtain ⟨f, hfinj, hfq, hfZ, hfadj⟩ : ∃ f : A → V, Function.Injective f ∧ f q = x ∧
      (∀ a, f a ∉ Z) ∧ ∀ a b, D.Adj a.1 b.1 → G.Adj (f a) (f b) := by
    have hcut (p : V → Prop) [DecidablePred p] :
        #{y | p y} ≤ Z.card + #{y : (Zᶜ : Finset V) | p y.1} := by
      rw [card_filter_coe, degree_split Z p]; exact add_le_add_left (card_filter_le Z p) _
    obtain ⟨T, hT, hO⟩ := hD
    have : Nonempty A := ⟨q⟩
    obtain ⟨DA', hle, hDA'⟩ := exists_orientedTree_of_acyclic
      (⟨fun a b => D.Adj a.1 b.1⟩ : Digraph A) (hT.isAcyclic.induce (A : Set W))
      ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
    obtain ⟨f, hf, hq⟩ := embeds_rooted_of_minDeg_ge A.card (card_pos.mpr ⟨q.1, q.2⟩)
      DA' (Fintype.card_coe A) hDA' q (⟨fun a b => G.Adj a.1 b.1⟩ : Digraph (Zᶜ : Finset V))
      (fun a => hG.1 a.1) (n - 7) (by omega)
      (fun v => show n - 7 ≤ #{y : (Zᶜ : Finset V) | G.Adj v.1 y.1} ∧
        n - 7 ≤ #{y : (Zᶜ : Finset V) | G.Adj y.1 v.1} from
        ⟨by have := hcut (G.Adj v.1); have := hb v.1; omega,
        by have := hcut (G.Adj · v.1); have := hb v.1; omega⟩) ⟨x, mem_compl.mpr hxZ⟩
    exact ⟨fun a => (f a).1, fun _ _ h => hf (Subtype.ext h), congrArg Subtype.val hq,
      fun a => mem_compl.mp (f a).2, fun a b h => f.map_adj' (hle a b h)⟩
  let Im := univ.image f
  have hImc : Im.card + 6 = n := by
    simpa only [Im, card_image_of_injective _ hfinj, card_univ, Fintype.card_coe] using hA
  have hmemIm (a : A) : f a ∈ Im := mem_image_of_mem f (mem_univ _)
  let pa : L → A := fun l => ⟨par l.1, mem_compl.mpr (hpar l.1 l.2).2.1⟩
  let t : L → Finset V := fun l =>
    if D.Adj (par l.1) l.1 then Imᶜ.filter (fun y => G.Adj (f (pa l)) y)
    else Imᶜ.filter (fun y => G.Adj y (f (pa l)))
  have hcardsub (s : Finset L) (p : W → Prop) [DecidablePred p]
      (hp : ∀ l ∈ s, p l.1) : s.card ≤ (L.filter p).card :=
    card_le_card_of_injOn (·.1) (fun l hl => mem_filter.2 ⟨l.2, hp l hl⟩) fun _ _ _ _ => Subtype.ext
  have hHall (s : Finset L) : s.card ≤ (s.biUnion t).card := by
    by_contra! hlt
    have hsL : s.card ≤ 6 := by simpa [hk] using card_le_univ s
    by_cases hgood : ∃ l ∈ s, D.Adj q₀ l.1
    · obtain ⟨l, hls, hlo⟩ := hgood
      have hlp : par l.1 = q₀ := ((hpar l.1 l.2).2.2 q₀ (Or.inr hlo)).symm
      have hfl : f (pa l) = x := (congrArg f (Subtype.ext hlp : pa l = q)).trans hfq
      have h1 := card_le_card (subset_biUnion_of_mem t hls)
      have h2 := degree_split Im (fun y => G.Adj x y)
      have h3 := degree_on_add hG (hfl ▸ hmemIm (pa l))
      rw [show t l = _ from if_pos (hlp ▸ hlo), hfl] at h1
      omega
    push Not at hgood
    obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < s.card)
    set B := s.biUnion t
    have hsm : ∀ l ∈ s, t l ⊆ B := fun l hl => subset_biUnion_of_mem t hl
    let so := s.filter (fun l => D.Adj (par l.1) l.1)
    let si := s.filter (fun l => ¬ D.Adj (par l.1) l.1)
    have hsosi : so.card + si.card = s.card := card_filter_add_card_filter_not _
    let Ps := so.image (fun l => f (pa l))
    let Qs := si.image (fun l => f (pa l))
    have hPsIm : Ps ⊆ Im := image_subset_iff.2 fun l _ => hmemIm _
    have hQsIm : Qs ⊆ Im := image_subset_iff.2 fun l _ => hmemIm _
    have hsmallin : ∀ y ∈ Qs, Imᶜ.filter (fun u => G.Adj u y) ⊆ B := by
      intro y hy
      obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hy
      exact (if_neg (mem_filter.mp hl₁).2 : t l₁ = _) ▸ hsm l₁ (mem_filter.mp hl₁).1
    have hPin : ∀ y ∈ Ps, #{u ∈ Ps | G.Adj u y} + 3 ≤ B.card := by
      intro y hy
      obtain ⟨l₁, hl₁, rfl⟩ := mem_image.mp hy
      have h1 := card_le_card (hsm l₁ (mem_filter.mp hl₁).1)
      rw [show t l₁ = _ from if_pos (mem_filter.mp hl₁).2] at h1
      have h2 := degree_split Im (fun u => G.Adj (f (pa l₁)) u)
      have h3 := degree_on_add hG (hPsIm hy)
      have h4 := card_le_card (filter_subset_filter (fun u => G.Adj u (f (pa l₁))) hPsIm)
      have h5 := (hb (f (pa l₁))).1
      omega
    have hQout : ∀ y ∈ Qs, #{u ∈ Qs | G.Adj y u} + 3 ≤ B.card := by
      intro y hy
      have h1 := card_le_card (hsmallin y hy)
      have h2 := degree_split Im (fun u => G.Adj u y)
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
    have hPc : Ps.card ≤ 2 * (B.card - 3) + 1 :=
      dom_count hG _ _ (Or.inl fun y hy => Nat.le_sub_of_add_le (hPin y hy))
    have hQc : Qs.card ≤ 2 * (B.card - 3) + 1 :=
      dom_count hG _ _ (Or.inr fun y hy => Nat.le_sub_of_add_le (hQout y hy))
    have hsoJ : so.card ≤ J * Ps.card := by
      apply card_le_mul_card_image
      intro y hy
      obtain ⟨l₁, _, rfl⟩ := mem_image.mp hy
      refine (hcardsub _ (D.Adj (par l₁.1)) fun l hl => ?_).trans (hJ _)
      exact Subtype.mk.inj (hfinj (mem_filter.1 hl).2) ▸
        (mem_filter.1 (mem_filter.1 hl).1).2
    have hsi_cap (j : ℕ) (hj : ∀ w, #{l ∈ L | D.Adj l w} ≤ j) : si.card ≤ j * Qs.card := by
      apply card_le_mul_card_image
      intro y hy
      obtain ⟨l₁, _, rfl⟩ := mem_image.mp hy
      refine (hcardsub _ (D.Adj · (par l₁.1)) fun l hl => ?_).trans (hj _)
      exact Subtype.mk.inj (hfinj (mem_filter.1 hl).2) ▸
        (hpar l.1 l.2).1.resolve_right (mem_filter.1 (mem_filter.1 hl).1).2
    have hso2 : so.card + J ≤ K := by
      rw [← hJdef, ← hKdef, ← card_filter_coe L (D.Adj q₀), ← card_union_of_disjoint]
      · exact hcardsub _ _ fun l hl => (mem_union.1 hl).elim (fun h => ⟨_, (mem_filter.1 h).2⟩)
          fun h => ⟨_, (mem_filter.1 h).2⟩
      · exact Finset.disjoint_left.2 fun l h1 h2 => hgood l (mem_filter.1 h1).1 (mem_filter.1 h2).2
    have hsi2 : si.card + K ≤ 6 := by
      have := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
      have := hcardsub si (fun l => ¬ ∃ z, D.Adj z l) fun l hl ⟨z, hz⟩ =>
        (mem_filter.1 hl).2 ((hpar l.1 l.2).2.2 z (Or.inr hz) ▸ hz)
      omega
    have hsiJ := hsi_cap J fun w => (hj w).trans hjJ
    rcases h with hk4 | hlt
    · obtain rfl | rfl | _ : J = 1 ∨ J = 2 ∨ 3 ≤ J := by omega
      · have ⟨htri, hdom⟩ := inTriangle_of_small_in hG (fun y => (hb y).2) hImc (by omega) hQsIm
          (by omega) hsmallin
        have ⟨hnx, y, hy, hyx⟩ := hZ Qs htri
          (Finset.disjoint_left.2 (forall_mem_image.2 fun l _ => hfZ _))
        exact not_adj_rev_tourn hG hyx (hdom x (hfq ▸ hmemIm q) hnx y hy)
      all_goals omega
    · have := hsi_cap (J - 1) fun w => by have := hj w; omega
      obtain rfl | rfl | _ : J = 1 ∨ J = 2 ∨ 3 ≤ J := by omega
      all_goals omega
  obtain ⟨g, hg_inj, hg_mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  have hg (l : L) : g l ∈ Imᶜ ∧ (D.Adj (par l.1) l.1 → G.Adj (f (pa l)) (g l)) ∧
      (¬ D.Adj (par l.1) l.1 → G.Adj (g l) (f (pa l))) := by
    have h := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1 <;> simp only [t, ho, ↓reduceIte, mem_filter] at h <;> tauto
  obtain ⟨T, _, hO⟩ := hD
  refine ⟨⟨fun w => if hw : w ∈ L then g ⟨w, hw⟩ else f ⟨w, mem_compl.mpr hw⟩, fun {u v} huv => ?_⟩,
    Function.Injective.dite (· ∈ L) (f' := fun w => f ⟨w, mem_compl.mpr w.2⟩) hg_inj
      (fun a b h => Subtype.ext (Subtype.mk.inj (hfinj h)))
      fun h => mem_compl.1 (hg _).1 (h ▸ hmemIm _)⟩
  by_cases hu : u ∈ L
  · obtain rfl := (hpar u hu).2.2 v (Or.inl huv)
    simp only [hu, (hpar u hu).2.1, ↓reduceDIte]
    exact (hg ⟨u, hu⟩).2.2 ((hO.2 _ _ (hO.1 _ _ huv)).mp huv)
  by_cases hv : v ∈ L
  · obtain rfl := (hpar v hv).2.2 u (Or.inr huv)
    simp only [hu, hv, ↓reduceDIte]
    exact (hg ⟨v, hv⟩).2.1 huv
  simp only [hu, hv, ↓reduceDIte]
  exact hfadj ⟨u, mem_compl.mpr hu⟩ ⟨v, mem_compl.mpr hv⟩ huv

private theorem six_embed :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro n _ _ W _ _ D _ hW hD hk hn hn' V _ _ G _ hV hG _ _ _ hb _
  replace hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4 := fun x =>
    ⟨(hb x).1, by have := out_add_in hG x; have := (hb x).2; omega⟩
  classical
  let L : Finset W := univ.filter (fun w => #{z | D.Adj w z ∨ D.Adj z w} = 1)
  have hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1 := fun w => by simp [L]
  have hleaf : ∀ l ∈ L, ∃ p, (D.Adj l p ∨ D.Adj p l) ∧ p ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = p := by
    intro l hl
    obtain ⟨p, hp⟩ := card_eq_one.mp ((hL l).mp hl)
    obtain ⟨hpm, hpu⟩ := eq_singleton_iff_unique_mem.mp hp
    have hadj := (mem_filter.mp hpm).2
    exact ⟨p, hadj, fun hpL => leaf_nbr_not_leaf D hD (by omega) l p ((hL l).mp hl) hadj
      ((hL p).mp hpL), fun z hz => hpu z (mem_filter.2 ⟨mem_univ _, hz⟩)⟩
  choose! par hpar using hleaf
  obtain ⟨T, hT, hO⟩ := id hD
  let D' : Digraph W := ⟨fun u v => D.Adj v u⟩
  let G' : Digraph V := ⟨fun u v => G.Adj v u⟩
  let : DecidableRel D'.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  let : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have hLc : L.card = 6 := hk
  obtain ⟨l₀, _⟩ : L.Nonempty := card_pos.mp (by omega)
  have : Nonempty W := ⟨l₀⟩
  obtain ⟨w₀, _, hw₀⟩ := exists_max_image univ (fun w => #{l ∈ L | D.Adj w l}) univ_nonempty
  obtain ⟨w₁, _, hw₁⟩ := exists_max_image univ (fun w => #{l ∈ L | D.Adj l w}) univ_nonempty
  let J₀ := #{l ∈ L | D.Adj w₀ l}
  let J₁ := #{l ∈ L | D.Adj l w₁}
  let K₀ := #{l ∈ L | ∃ z, D.Adj z l}
  let K₁ := #{l ∈ L | ∃ z, D.Adj l z}
  have hK : K₀ + K₁ ≤ 6 := by
    have h : Disjoint (L.filter fun l => ∃ z, D.Adj z l) (L.filter fun l => ∃ z, D.Adj l z) :=
      disjoint_filter.2 fun l hl ⟨z, hz⟩ ⟨y, hy⟩ => (hO.2 _ _ (hO.1 _ _ hz)).mp hz
        (((hpar l hl).2.2 z (Or.inr hz)).trans ((hpar l hl).2.2 y (Or.inl hy)).symm ▸ hy)
    exact (card_union_of_disjoint h).symm.trans_le
      ((card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hLc.le)
  by_cases h : J₁ ≤ J₀ ∧ (K₀ ≠ 4 ∨ J₁ < J₀)
  · exact six_embed_out hn hn' D hW hD G hV hG hb L hLc par hpar w₀ J₀ K₀ J₁ rfl rfl
      (fun w => hw₀ w (mem_univ _)) (fun w => hw₁ w (mem_univ _)) h.1 h.2
  · exact embeds_rev (six_embed_out hn hn' D' hW
      ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩ G' hV
      ⟨hG.1, fun u v huv => hG.2 v u huv.symm⟩ (fun x => ⟨(hb x).2, (hb x).1⟩) L hLc par
      (fun l hl => ⟨(hpar l hl).1.symm, (hpar l hl).2.1, fun z hz => (hpar l hl).2.2 z hz.symm⟩)
      w₁ J₁ K₁ J₀ rfl rfl (fun w => hw₁ w (mem_univ _)) (fun w => hw₀ w (mem_univ _))
      (by omega) (by omega))

end ProofWork.SumnerSixLeaves

open ProofWork.SumnerSixLeaves in
theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.H2 := by
  exact six_embed
