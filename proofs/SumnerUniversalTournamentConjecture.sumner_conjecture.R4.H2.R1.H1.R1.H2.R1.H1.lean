import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Five-leaf trees in tournaments of minimum in-degree and out-degree at least `n - 4`.

Send a leaf parent to a vertex of high degree in the direction of its leaves. A Hall obstruction
among the remaining leaves forces either two parents with complementary neighborhoods or three
parents that form a directed triangle with identical neighborhoods outside the triangle. In each
case all but one parent image determine the last, while the rooted greedy embedding admits two
choices for one of the parent images.
-/

namespace OMA.SumnerFiveLeaves

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1

private def along {V : Type} (G : Digraph V) (b : Bool) : Digraph V :=
  ⟨fun x y => if b then G.Adj x y else G.Adj y x⟩

private instance {V : Type} (G : Digraph V) [DecidableRel G.Adj] (b : Bool) :
    DecidableRel (along G b).Adj :=
  fun x y => inferInstanceAs (Decidable (if b then G.Adj x y else G.Adj y x))

private lemma along_flip {V : Type} (G : Digraph V) (b : Bool) (x y : V) :
    (along G (!b)).Adj x y ↔ (along G b).Adj y x := by
  cases b <;> rfl

private lemma along_tournament {V : Type} {G : Digraph V} (hG : G.IsTournament) (b : Bool) :
    (along G b).IsTournament := by
  cases b
  · exact ⟨hG.1, fun x y h => hG.2 y x h.symm⟩
  · exact hG

private lemma along_out_ge {n : ℕ} (hn : 2 ≤ n) {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    (hV : Fintype.card V = 2 * n - 2) (b : Bool) :
    ∃ x, n - 1 ≤ #{u | (along G b).Adj x u} :=
  exists_out_ge hn (along_tournament hG b) hV

private lemma along_min_degree {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hd : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4)
    (b : Bool) (x : V) : n ≤ #{u | (along G b).Adj x u} + 4 := by
  cases b
  · simpa only [along, Bool.false_eq_true, if_false] using (hd x).2
  · simpa only [along, if_true] using (hd x).1

/-- With two available choices at each greedy step, the embeddings can differ on exactly
one member of any prescribed nonempty set away from the root. The leaf deletion follows
SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H2. -/
private lemma rooted_two {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (hirr : ∀ v, ¬ G.Adj v v) (d : ℕ)
    (hdeg : ∀ v : V, d ≤ #{u | G.Adj v u} ∧ d ≤ #{u | G.Adj u v}) :
    ∀ (m : ℕ), m + 1 ≤ d →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) (x : V) (B : Finset W), B.Nonempty → r ∉ B →
          ∃ f g : D →g G, Function.Injective f ∧ Function.Injective g ∧ f r = x ∧ g r = x ∧
            ∃ b ∈ B, f b ≠ g b ∧ ∀ w ∈ B, w ≠ b → f w = g w := by
  intro m
  induction m with
  | zero =>
    intro _ W _ _ D _ hW _ r
    have := Fintype.card_pos (α := W) (h := ⟨r⟩)
    omega
  | succ m ih =>
    intro hm W _ _ D _ hW hD r x B hB hr
    classical
    obtain ⟨b, hb⟩ := hB
    have : Nontrivial W := ⟨⟨b, r, fun h => hr (h ▸ hb)⟩⟩
    obtain ⟨T, hT, hO⟩ := hD
    obtain ⟨l₁, l₂, hne, h₁, h₂⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l, hlr, hl⟩ : ∃ l, l ≠ r ∧ T.degree l = 1 := by
      by_cases h : l₁ = r
      · exact ⟨l₂, fun h' => hne (h.trans h'.symm), h₂⟩
      · exact ⟨l₁, h, h₁⟩
    obtain ⟨p, hp⟩ := card_eq_one.mp ((T.card_neighborFinset_eq_degree l).trans hl)
    have hlp : T.Adj l p := (mem_neighborFinset ..).mp (hp.symm ▸ mem_singleton_self p)
    have huniq : ∀ z, T.Adj l z → z = p := fun z hz =>
      mem_singleton.mp (hp ▸ (mem_neighborFinset ..).mpr hz)
    let S : Finset W := univ.erase l
    have hS (w : W) : w ∈ S ↔ w ≠ l := by simp [S]
    have hSc : Fintype.card S = m := by
      rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ, hW]
      omega
    let r' : S := ⟨r, (hS r).mpr hlr.symm⟩
    let p' : S := ⟨p, (hS p).mpr (T.ne_of_adj hlp).symm⟩
    let D' : Digraph S := ⟨fun u v => D.Adj u.1 v.1⟩
    have hD' : IsOrientedTree D' := by
      have hset : (S : Set W) = ({l} : Set W)ᶜ := by ext w; simp [S]
      refine ⟨T.induce (S : Set W), ⟨?_, hT.isAcyclic.induce _⟩,
        fun u v h => hO.1 u.1 v.1 h, fun u v h => hO.2 u.1 v.1 h⟩
      exact (congrArg (fun U : Set W => (T.induce U).Connected) hset).mpr
        (hT.connected.induce_compl_singleton_of_degree_eq_one hl)
    have extend (f : D' →g G) (hf : Function.Injective f) :
        ∃ f₁ f₂ : D →g G, Function.Injective f₁ ∧ Function.Injective f₂ ∧ f₁ l ≠ f₂ l ∧
          (∀ w : S, f₁ w.1 = f w) ∧ (∀ w : S, f₂ w.1 = f w) := by
      let I : Finset V := univ.image f
      have hIc : I.card = m := by rw [card_image_of_injective _ hf, card_univ, hSc]
      let b : Bool := decide (D.Adj p l)
      let N : Finset V := {z | (along G b).Adj (f p') z}
      have hN : d ≤ N.card := by
        cases hb : b
        · simpa [N, hb, along] using (hdeg (f p')).2
        · simpa [N, hb, along] using (hdeg (f p')).1
      have htwo : 1 < (N \ I).card := by
        have := le_card_sdiff I N
        omega
      obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := one_lt_card.mp htwo
      have make (z : V) (hz : z ∈ N \ I) :
          ∃ g : D →g G, Function.Injective g ∧ g l = z ∧ ∀ w : S, g w.1 = f w := by
        let g (w : W) : V := if hw : w = l then z else f ⟨w, (hS w).mpr hw⟩
        have hNg := (mem_filter.mp (mem_sdiff.mp hz).1).2
        have hIg : ∀ w : S, f w ≠ z :=
          fun w he => (mem_sdiff.mp hz).2 (he ▸ mem_image_of_mem f (mem_univ w))
        have hgl : g l = z := by simp [g]
        have hgS (w : S) : g w.1 = f w := by simp [g, (hS w.1).mp w.2]
        refine ⟨⟨g, ?_⟩, ?_, hgl, hgS⟩
        · intro u v huv
          by_cases hu : u = l <;> by_cases hv : v = l
          · exact (T.ne_of_adj (hO.1 _ _ huv) (hu.trans hv.symm)).elim
          · subst u
            have he := huniq v (hO.1 _ _ huv)
            subst v
            have hn : ¬ D.Adj p l := (hO.2 _ _ (hO.1 _ _ huv)).mp huv
            rw [hgl, hgS p']
            simpa [along, b, hn] using hNg
          · subst v
            have he := huniq u (hO.1 _ _ huv).symm
            subst u
            rw [hgl, hgS p']
            simpa [along, b, huv] using hNg
          · simpa [g, hu, hv] using
              f.map_adj' (u := ⟨u, (hS u).mpr hu⟩) (v := ⟨v, (hS v).mpr hv⟩) huv
        · intro u v h
          change g u = g v at h
          by_cases hu : u = l <;> by_cases hv : v = l
          · exact hu.trans hv.symm
          · exact (hIg ⟨v, (hS v).mpr hv⟩ (by simpa [g, hu, hv] using h.symm)).elim
          · exact (hIg ⟨u, (hS u).mpr hu⟩ (by simpa [g, hu, hv] using h)).elim
          · exact congrArg Subtype.val (hf (by simpa [g, hu, hv] using h))
      obtain ⟨f₁, hf₁, h₁, hf₁S⟩ := make z₁ hz₁
      obtain ⟨f₂, hf₂, h₂, hf₂S⟩ := make z₂ hz₂
      exact ⟨f₁, f₂, hf₁, hf₂, fun h => hz (h₁.symm.trans (h.trans h₂)), hf₁S, hf₂S⟩
    by_cases hlB : l ∈ B
    · have hpos : 1 ≤ m := by
        have : 1 < Fintype.card W := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
        omega
      obtain ⟨f, hf, hfr⟩ := embeds_rooted_of_minDeg_ge m hpos D' hSc hD' r' G
        hirr d (by omega) hdeg x
      obtain ⟨f₁, f₂, hf₁, hf₂, hne, h₁, h₂⟩ := extend f hf
      exact ⟨f₁, f₂, hf₁, hf₂, (h₁ r').trans hfr, (h₂ r').trans hfr, l, hlB, hne,
        fun w _ hw => (h₁ ⟨w, (hS w).mpr hw⟩).trans (h₂ ⟨w, (hS w).mpr hw⟩).symm⟩
    · let B' : Finset S := univ.filter (fun w : S => w.1 ∈ B)
      have hbS : b ∈ S := (hS b).mpr (fun h => hlB (h ▸ hb))
      obtain ⟨f, g, hf, hg, hfr, hgr, a, ha, hne, heq⟩ :=
        ih (by omega) D' hSc hD' r' x B' ⟨⟨b, hbS⟩, by simp [B', hb]⟩
          (by simpa [B', r'] using hr)
      obtain ⟨f₁, _, hf₁, _, _, h₁, _⟩ := extend f hf
      obtain ⟨g₁, _, hg₁, _, _, h₂, _⟩ := extend g hg
      refine ⟨f₁, g₁, hf₁, hg₁, (h₁ r').trans hfr, (h₂ r').trans hgr, a.1,
        (mem_filter.mp ha).2, ?_, ?_⟩
      · rw [h₁ a, h₂ a]; exact hne
      · intro w hw hwa
        let w' : S := ⟨w, (hS w).mpr (fun h => hlB (h ▸ hw))⟩
        exact (h₁ w').trans ((heq w' (by simp [B', w', hw])
          (fun h => hwa (congrArg Subtype.val h))).trans (h₂ w').symm)

private def candidates {L A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (pa : L → A) (dir : L → Bool) (f : A → V)
    (l : L) : Finset V :=
  (univ \ univ.image f).filter ((along G (dir l)).Adj (f (pa l)))

/-- Attach leaves by Hall's theorem, as in
SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H1.R1.H2.R1. -/
private lemma attach_of_hall {W V : Type} [Fintype W] [DecidableEq W] [Fintype V]
    [DecidableEq V] {D : Digraph W} [DecidableRel D.Adj] {G : Digraph V} [DecidableRel G.Adj]
    (hD : IsOrientedTree D) (L : Finset W) (pa : L → ↥(Lᶜ : Finset W))
    (hpa : ∀ l : L, ∀ z, D.Adj l.1 z ∨ D.Adj z l.1 → z = (pa l).1)
    (dir : L → Bool) (hdir : ∀ l : L, dir l = true ↔ D.Adj (pa l).1 l.1)
    (f : ↥(Lᶜ : Finset W) → V) (hfi : Function.Injective f)
    (hf : ∀ u v : ↥(Lᶜ : Finset W), D.Adj u.1 v.1 → G.Adj (f u) (f v))
    (hhall : ∀ s : Finset L, s.card ≤ (s.biUnion (candidates G pa dir f)).card) : Embeds D G := by
  classical
  obtain ⟨g, hgi, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective
    (candidates G pa dir f)).mp hhall
  obtain ⟨T, _, hO⟩ := hD
  have hg' (l : L) : (along G (dir l)).Adj (f (pa l)) (g l) :=
    (mem_filter.mp (hg l)).2
  have hdisj (a : ↥(Lᶜ : Finset W)) (l : L) : f a ≠ g l :=
    fun h => (mem_sdiff.mp (mem_filter.mp (hg l)).1).2 (h ▸ mem_image_of_mem f (mem_univ a))
  let F (w : W) : V := if hw : w ∈ L then g ⟨w, hw⟩ else f ⟨w, mem_compl.mpr hw⟩
  refine ⟨⟨F, ?_⟩, ?_⟩
  · intro u v huv
    by_cases hu : u ∈ L
    · let l : L := ⟨u, hu⟩
      have hv : v = (pa l).1 := hpa l v (Or.inl huv)
      subst v
      have hvL : (pa l).1 ∉ L := mem_compl.mp (pa l).2
      have hd : dir l = false := by
        cases hh : dir l
        · rfl
        · exact ((hO.2 _ _ (hO.1 _ _ huv)).mp huv ((hdir l).mp hh)).elim
      simpa [F, hu, hvL, l, along, hd] using hg' l
    · by_cases hv : v ∈ L
      · let l : L := ⟨v, hv⟩
        have h : u = (pa l).1 := hpa l u (Or.inr huv)
        have hd : dir l = true := (hdir l).mpr (h ▸ huv)
        have hsub : (⟨u, mem_compl.mpr hu⟩ : ↥(Lᶜ : Finset W)) = pa l :=
          Subtype.ext h
        simpa [F, hu, hv, along, hd, hsub, l] using hg' l
      · simpa [F, hu, hv] using hf ⟨u, mem_compl.mpr hu⟩ ⟨v, mem_compl.mpr hv⟩ huv
  · intro u v h
    change F u = F v at h
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · exact congrArg Subtype.val (hgi (by simpa [F, hu, hv] using h))
    · exact (hdisj ⟨v, mem_compl.mpr hv⟩ ⟨u, hu⟩ (by simpa [F, hu, hv] using h.symm)).elim
    · exact (hdisj ⟨u, mem_compl.mpr hu⟩ ⟨v, hv⟩ (by simpa [F, hu, hv] using h)).elim
    · exact congrArg Subtype.val (hfi (by simpa [F, hu, hv] using h))

private lemma inner_degree_sum {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (I : Finset V) {x : V} (hx : x ∈ I) :
    #{y ∈ I | G.Adj x y} + #{y ∈ I | G.Adj y x} + 1 = I.card := by
  have hdis : Disjoint (I.filter (G.Adj x)) (I.filter (fun y => G.Adj y x)) :=
    disjoint_left.mpr fun _ hy hz => not_adj_rev_tourn hG (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have hjoin : I.filter (G.Adj x) ∪ I.filter (fun y => G.Adj y x) = I.erase x := by
    ext y
    simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hI, h⟩ | ⟨hI, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, hI⟩
      · exact ⟨ne_of_adj_tourn hG h, hI⟩
    · rintro ⟨hne, hy⟩
      exact (adj_or_rev_tourn hG hne.symm).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩)
  rw [← card_union_of_disjoint hdis, hjoin]
  exact card_erase_add_one hx

private lemma degree_split {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (I : Finset V) {x : V} (hx : x ∈ I) :
    #{y | G.Adj x y} + #{y ∈ I | G.Adj y x} + 1 =
      I.card + #{y ∈ univ \ I | G.Adj x y} := by
  have hdis : Disjoint (I.filter (G.Adj x)) ((univ \ I).filter (G.Adj x)) :=
    disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp (mem_filter.mp hz).1).2 (mem_filter.mp hy).1
  have hjoin : I.filter (G.Adj x) ∪ (univ \ I).filter (G.Adj x) = univ.filter (G.Adj x) := by
    ext y
    simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have h := card_union_of_disjoint hdis
  rw [hjoin] at h
  change #{y | G.Adj x y} = #{y ∈ I | G.Adj x y} + #{y ∈ univ \ I | G.Adj x y} at h
  have := inner_degree_sum hG I hx
  omega

private def complementary {V : Type} (G : Digraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ∀ z, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj z y)

private lemma complementary_right_unique {V : Type} {G : Digraph V} (hG : G.IsTournament)
    {x y z : V} (hxy : complementary G x y) (hxz : complementary G x z) : y = z := by
  by_contra h
  have hzy := (hxy.2 z (ne_of_adj_tourn hG hxz.1).symm (Ne.symm h)).mp hxz.1
  have hyz := (hxz.2 y (ne_of_adj_tourn hG hxy.1).symm h).mp hxy.1
  exact not_adj_rev_tourn hG hyz hzy

private lemma complementary_left_unique {V : Type} {G : Digraph V} (hG : G.IsTournament)
    {x y z : V} (hxy : complementary G x y) (hzy : complementary G z y) : x = z := by
  by_contra h
  have hxz := (hxy.2 z (Ne.symm h) (ne_of_adj_tourn hG hzy.1)).mpr hzy.1
  have hzx := (hzy.2 x h (ne_of_adj_tourn hG hxy.1)).mpr hxy.1
  exact not_adj_rev_tourn hG hxz hzx

private def cyclicModule {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (X : Finset V) : Prop :=
  X.card = 3 ∧ (∀ x ∈ X, #{y ∈ X | G.Adj y x} ≤ 1) ∧
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∉ X, G.Adj x z ↔ G.Adj y z

private lemma indeg_one_of_triple {V : Type} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (X : Finset V) (hc : X.card = 3)
    (hsmall : ∀ x ∈ X, #{y ∈ X | G.Adj y x} ≤ 1) {x : V} (hx : x ∈ X) :
    #{y ∈ X | G.Adj y x} = 1 := by
  by_contra h
  have he : X.filter (fun y => G.Adj y x) = ∅ :=
    card_eq_zero.mp (by have := hsmall x hx; omega)
  have hc' : 1 < (X.erase x).card := by
    have := card_erase_add_one hx
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc'
  obtain ⟨hax, haX⟩ := mem_erase.mp ha
  obtain ⟨hbx, hbX⟩ := mem_erase.mp hb
  have hforward (y : V) (hy : y ∈ X) (hne : y ≠ x) : G.Adj x y :=
    (adj_or_rev_tourn hG hne.symm).resolve_right (fun h => by
      have hy' : y ∈ X.filter (fun y => G.Adj y x) := mem_filter.mpr ⟨hy, h⟩
      rw [he] at hy'
      exact notMem_empty y hy')
  rcases adj_or_rev_tourn hG hab with h₁ | h₂
  · have htwo : 1 < #{y ∈ X | G.Adj y b} := one_lt_card.mpr ⟨a, mem_filter.mpr ⟨haX, h₁⟩,
      x, mem_filter.mpr ⟨hx, hforward b hbX hbx⟩, hax⟩
    have := hsmall b hbX
    omega
  · have htwo : 1 < #{y ∈ X | G.Adj y a} := one_lt_card.mpr ⟨b, mem_filter.mpr ⟨hbX, h₂⟩,
      x, mem_filter.mpr ⟨hx, hforward a haX hax⟩, hbx⟩
    have := hsmall a haX
    omega

private lemma cyclicModule_unique {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) {X Y : Finset V} (hX : cyclicModule G X) (hY : cyclicModule G Y)
    {a b : V} (hab : a ≠ b) (haX : a ∈ X) (hbX : b ∈ X) (haY : a ∈ Y) (hbY : b ∈ Y) :
    X = Y := by
  apply eq_of_subset_of_card_le _ (by rw [hX.1, hY.1])
  intro z hz
  by_contra h
  have hza : z ≠ a := fun e => h (e ▸ haY)
  have hin := indeg_one_of_triple hG X hX.1 hX.2.1 hz
  have hsum := inner_degree_sum hG X hz
  have hc := hX.1
  rcases adj_or_rev_tourn hG hza.symm with haz | hza'
  · have hbz := (hY.2.2 a haY b hbY z h).mp haz
    have htwo : 1 < #{y ∈ X | G.Adj y z} := one_lt_card.mpr ⟨a, mem_filter.mpr ⟨haX, haz⟩,
      b, mem_filter.mpr ⟨hbX, hbz⟩, hab⟩
    omega
  · have hznb : z ≠ b := fun e => h (e ▸ hbY)
    have hzb : G.Adj z b := (adj_or_rev_tourn hG hznb).resolve_right
      (fun hbz => not_adj_rev_tourn hG ((hY.2.2 a haY b hbY z h).mpr hbz) hza')
    have htwo : 1 < #{y ∈ X | G.Adj z y} := one_lt_card.mpr ⟨a, mem_filter.mpr ⟨haX, hza'⟩,
      b, mem_filter.mpr ⟨hbX, hzb⟩, hab⟩
    omega

section Hall

variable {L A V : Type} [Fintype A] [Fintype V] [DecidableEq V]
  {G : Digraph V} [DecidableRel G.Adj] {pa : L → A} {dir : L → Bool} {f : A → V}

private def side (dir : L → Bool) (s : Finset L) (b : Bool) : Finset L :=
  s.filter (fun l => dir l = b)

private lemma side_card (dir : L → Bool) (s : Finset L) (b : Bool) :
    (side dir s b).card + (side dir s (!b)).card = s.card := by
  have h : side dir s (!b) = s.filter (fun l => dir l ≠ b) := by
    apply filter_congr
    intro l _
    cases b <;> cases dir l <;> simp
  rw [h]
  exact card_filter_add_card_filter_not _

private def parentImages (pa : L → A) (dir : L → Bool) (f : A → V)
    (s : Finset L) (b : Bool) : Finset V :=
  (side dir s b).image (fun l => f (pa l))

private lemma candidate_bound {n : ℕ} (hG : G.IsTournament)
    (hd : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4)
    (hc : (univ.image f).card + 5 = n) (l : L) :
    #{y ∈ univ.image f | (along G (dir l)).Adj y (f (pa l))} + 2 ≤
      (candidates G pa dir f l).card := by
  have h := degree_split (along_tournament hG (dir l)) (univ.image f)
    (mem_image_of_mem f (mem_univ (pa l)))
  have hb := along_min_degree hd (dir l) (f (pa l))
  change _ + _ + 1 = _ + (candidates G pa dir f l).card at h
  omega

private lemma parents_dom_bound (hG : G.IsTournament) (s : Finset L)
    (hsmall : ∀ l ∈ s, #{y ∈ univ.image f | (along G (dir l)).Adj y (f (pa l))} + 2 ≤
      (candidates G pa dir f l).card) (b : Bool) :
    (parentImages pa dir f s b).card ≤ 2 * ((s.biUnion (candidates G pa dir f)).card - 2) + 1 := by
  refine dom_count (along_tournament hG b) _ _ (Or.inl ?_)
  intro x hx
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
  obtain ⟨hls, hb⟩ := mem_filter.mp hl
  have hsub : parentImages pa dir f s b ⊆ univ.image f := by
    intro y hy
    obtain ⟨l', _, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem f (mem_univ (pa l'))
  have h₁ := card_le_card (filter_subset_filter (fun y => (along G b).Adj y (f (pa l))) hsub)
  have h₂ := hsmall l hls
  rw [hb] at h₂
  have h₃ := card_le_card (subset_biUnion_of_mem (candidates G pa dir f) hls)
  omega

private lemma complementary_of_hall_two (hG : G.IsTournament) (s : Finset L)
    (hsmall : ∀ l ∈ s, #{y ∈ univ.image f | (along G (dir l)).Adj y (f (pa l))} + 2 ≤
      (candidates G pa dir f l).card)
    (hU : (s.biUnion (candidates G pa dir f)).card = 2)
    {a c : L} (ha : a ∈ s) (hc : c ∈ s) {b : Bool}
    (hba : dir a = b) (hbc : dir c = !b) :
    complementary (along G b) (f (pa a)) (f (pa c)) := by
  let I : Finset V := univ.image f
  let U : Finset V := s.biUnion (candidates G pa dir f)
  change U.card = 2 at hU
  let x := f (pa a)
  let y := f (pa c)
  have tight (l : L) (hl : l ∈ s) :
      candidates G pa dir f l = U ∧ #{z ∈ I | (along G (dir l)).Adj z (f (pa l))} = 0 := by
    have hsub := subset_biUnion_of_mem (candidates G pa dir f) hl
    have hle : (candidates G pa dir f l).card ≤ U.card := card_le_card hsub
    have h := hsmall l hl
    change #{z ∈ I | (along G (dir l)).Adj z (f (pa l))} + 2 ≤ _ at h
    exact ⟨eq_of_subset_of_card_le hsub (by omega), by omega⟩
  obtain ⟨hTa, hIa⟩ := tight a ha
  obtain ⟨hTc, hIc⟩ := tight c hc
  change #{z ∈ I | (along G (dir a)).Adj z x} = 0 at hIa
  change #{z ∈ I | (along G (dir c)).Adj z y} = 0 at hIc
  rw [hba] at hIa
  rw [hbc] at hIc
  simp only [along_flip] at hIc
  have hside (z : V) (hz : z ∉ I) : (along G b).Adj x z ↔ (along G b).Adj z y := by
    have h : candidates G pa dir f a = candidates G pa dir f c := hTa.trans hTc.symm
    have hm : z ∈ candidates G pa dir f a ↔ z ∈ candidates G pa dir f c := by rw [h]
    simpa [candidates, I, hz, hba, hbc, along_flip, x, y] using hm
  obtain ⟨z, hz⟩ : U.Nonempty := card_pos.mp (by exact hU.symm ▸ (by decide : 0 < 2))
  have hza : z ∈ candidates G pa dir f a := hTa.symm ▸ hz
  have hz' := mem_filter.mp hza
  have hnot : z ∉ I := (mem_sdiff.mp hz'.1).2
  have hzx : (along G b).Adj x z := by simpa [hba, x] using hz'.2
  have hxy : x ≠ y := fun h =>
    not_adj_rev_tourn (along_tournament hG b) hzx (h.symm ▸ (hside z hnot).mp hzx)
  have inner (z : V) (hz : z ∈ I) (hnx : z ≠ x) (hny : z ≠ y) :
      (along G b).Adj x z ∧ (along G b).Adj z y := by
    constructor
    · refine (adj_or_rev_tourn (along_tournament hG b) hnx.symm).resolve_right (fun h => ?_)
      have hp : 0 < #{u ∈ I | (along G b).Adj u x} := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
      omega
    · refine (adj_or_rev_tourn (along_tournament hG b) hny).resolve_right (fun h => ?_)
      have hp : 0 < #{u ∈ I | (along G b).Adj y u} := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
      omega
  refine ⟨(adj_or_rev_tourn (along_tournament hG b) hxy).resolve_right (fun h => ?_), ?_⟩
  · have hp : 0 < #{u ∈ I | (along G b).Adj u x} :=
      card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_image_of_mem f (mem_univ (pa c)), h⟩⟩
    omega
  · intro z hnx hny
    by_cases hzI : z ∈ I
    · obtain ⟨h₁, h₂⟩ := inner z hzI hnx hny
      exact iff_of_true h₁ h₂
    · exact hside z hzI

private lemma cyclicModule_of_hall_three (hG : G.IsTournament) (s : Finset L)
    (hsmall : ∀ l ∈ s, #{y ∈ univ.image f | (along G (dir l)).Adj y (f (pa l))} + 2 ≤
      (candidates G pa dir f l).card)
    (hU : (s.biUnion (candidates G pa dir f)).card = 3) (b : Bool)
    (hcard : (parentImages pa dir f s b).card = 3) :
    cyclicModule (along G b) (parentImages pa dir f s b) := by
  let H := along G b
  let I : Finset V := univ.image f
  let U : Finset V := s.biUnion (candidates G pa dir f)
  let X : Finset V := parentImages pa dir f s b
  have hUc : U.card = 3 := hU
  have hXI : X ⊆ I := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem f (mem_univ (pa l))
  have less (x : V) (hx : x ∈ X) : #{y ∈ I | H.Adj y x} ≤ 1 := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    obtain ⟨hls, hb⟩ := mem_filter.mp hl
    have h := hsmall l hls
    rw [hb] at h
    have ht := card_le_card (subset_biUnion_of_mem (candidates G pa dir f) hls)
    change #{y ∈ I | H.Adj y (f (pa l))} + 2 ≤ (candidates G pa dir f l).card at h
    omega
  have hcap (x : V) (hx : x ∈ X) : #{y ∈ X | H.Adj y x} ≤ 1 :=
    (card_le_card (filter_subset_filter _ hXI)).trans (less x hx)
  have hone (x : V) (hx : x ∈ X) : #{y ∈ X | H.Adj y x} = 1 :=
    indeg_one_of_triple (along_tournament hG b) X hcard hcap hx
  have inside (x : V) (hx : x ∈ X) (z : V) (hz : z ∈ I) (hn : z ∉ X) : H.Adj x z := by
    have hne : x ≠ z := fun he => hn (he ▸ hx)
    refine (adj_or_rev_tourn (along_tournament hG b) hne).resolve_right
      (fun h => ?_)
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [hone x hx]; decide : 0 < #{y ∈ X | H.Adj y x})
    have hy' := mem_filter.mp hy
    have hzy : z ≠ y := fun he => hn (he.symm ▸ hy'.1)
    have htwo : 1 < #{y ∈ I | H.Adj y x} := one_lt_card.mpr ⟨z, mem_filter.mpr ⟨hz, h⟩,
      y, mem_filter.mpr ⟨hXI hy'.1, hy'.2⟩, hzy⟩
    have := less x hx
    omega
  have outside (x : V) (hx : x ∈ X) (z : V) (hz : z ∉ I) : H.Adj x z ↔ z ∈ U := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
    obtain ⟨hls, hb⟩ := mem_filter.mp hl
    have hp := hsmall l hls
    rw [hb] at hp
    have hs := subset_biUnion_of_mem (candidates G pa dir f) hls
    have hle := (card_le_card (filter_subset_filter (fun y => H.Adj y (f (pa l))) hXI))
    have h₁ := hone (f (pa l)) (mem_image_of_mem _ hl)
    have ht : candidates G pa dir f l = U := eq_of_subset_of_card_le hs (by
      change #{y ∈ I | H.Adj y (f (pa l))} + 2 ≤ (candidates G pa dir f l).card at hp
      omega)
    rw [← ht]
    simp [candidates, I, hz, hb, H]
  refine ⟨hcard, hcap, fun x hx y hy z hzx => ?_⟩
  by_cases hz : z ∈ I
  · exact iff_of_true (inside x hx z hz hzx) (inside y hy z hz hzx)
  · exact (outside x hx z hz).trans (outside y hy z hz).symm

end Hall

section Groups

variable {L A : Type} [Fintype L] [DecidableEq A]

private def group (pa : L → A) (dir : L → Bool) (a : A) (b : Bool) : Finset L :=
  univ.filter (fun l => pa l = a ∧ dir l = b)

private lemma group_bound {V : Type} [DecidableEq V] {pa : L → A} {dir : L → Bool}
    {f : A → V} (hfi : Function.Injective f) {J : ℕ}
    (hJ : ∀ a b, (group pa dir a b).card ≤ J) (s : Finset L) (b : Bool) :
    (side dir s b).card ≤ J * (parentImages pa dir f s b).card := by
  apply card_le_mul_card_image
  intro y hy
  obtain ⟨l, _, rfl⟩ := mem_image.mp hy
  refine (card_le_card (show _ ⊆ group pa dir (pa l) b from ?_)).trans (hJ (pa l) b)
  intro k hk
  obtain ⟨hks, he⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_univ _, hfi he, (mem_filter.mp hks).2⟩

private lemma choose_root [DecidableEq L] (pa : L → A) (dir : L → Bool) (hL : Fintype.card L = 5) :
    ∃ (r : A) (b : Bool),
      3 ≤ (group pa dir r b).card ∨
      ((group pa dir r b).card = 2 ∧ ∀ a d, (group pa dir a d).card ≤ 2) ∨
      ((group pa dir r b).card = 1 ∧ (∀ a d, (group pa dir a d).card ≤ 1) ∧
        ∃ c, (side dir (univ \ group pa dir r b) (!c)).card ≤ 1) := by
  classical
  by_cases h3 : ∃ (a : A) (d : Bool), 3 ≤ (group pa dir a d).card
  · obtain ⟨a, d, h⟩ := h3
    exact ⟨a, d, Or.inl h⟩
  have hle₂ (a : A) (d : Bool) : (group pa dir a d).card ≤ 2 := by
    by_contra h
    exact h3 ⟨a, d, by omega⟩
  by_cases h2 : ∃ (a : A) (d : Bool), (group pa dir a d).card = 2
  · obtain ⟨a, d, h⟩ := h2
    exact ⟨a, d, Or.inr (Or.inl ⟨h, hle₂⟩)⟩
  have hle₁ (a : A) (d : Bool) : (group pa dir a d).card ≤ 1 := by
    by_contra h
    have := hle₂ a d
    exact h2 ⟨a, d, by omega⟩
  have hm (l : L) : l ∈ group pa dir (pa l) (dir l) :=
    mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩
  have hone (l : L) : (group pa dir (pa l) (dir l)).card = 1 :=
    le_antisymm (hle₁ _ _) (card_pos.mpr ⟨l, hm l⟩)
  obtain ⟨c, hc⟩ : ∃ c : Bool, (side dir (univ : Finset L) (!c)).card ≤ 2 := by
    have h := side_card dir univ true
    rw [card_univ, hL] at h
    by_cases h' : (side dir univ false).card ≤ 2
    · exact ⟨true, h'⟩
    · exact ⟨false, by change (side dir univ true).card ≤ 2; change
        (side dir univ true).card + (side dir univ false).card = 5 at h; omega⟩
  let M := side dir (univ : Finset L) (!c)
  change M.card ≤ 2 at hc
  have hsub (l : L) : side dir (univ \ group pa dir (pa l) (dir l)) (!c) ⊆ M :=
    filter_subset_filter _ sdiff_subset
  rcases M.eq_empty_or_nonempty with h | ⟨l, hl⟩
  · obtain ⟨l, _⟩ : (univ : Finset L).Nonempty := card_pos.mp (by rw [card_univ, hL]; decide)
    have hle := card_le_card (hsub l)
    rw [h, card_empty] at hle
    exact ⟨pa l, dir l, Or.inr (Or.inr ⟨hone l, hle₁, c, by omega⟩)⟩
  · have hs : side dir (univ \ group pa dir (pa l) (dir l)) (!c) ⊆ M.erase l := by
      intro k hk
      refine mem_erase.mpr ⟨?_, hsub l hk⟩
      intro he
      subst k
      exact (mem_sdiff.mp (mem_filter.mp hk).1).2 (hm l)
    have hle := card_le_card hs
    have ha := card_erase_add_one hl
    exact ⟨pa l, dir l, Or.inr (Or.inr ⟨hone l, hle₁, c, by omega⟩)⟩

end Groups

/-- A five-leaf tree embeds whenever the tournament has minimum semidegree at least `n - 4`. -/
private theorem embeds_five_leaves {n : ℕ} (hn : 10 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) (hfive : L.card = 5)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hd : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4) :
    Embeds D G := by
  classical
  let A : Finset W := Lᶜ
  have hAc : A.card + 5 = n := by
    have h := card_le_univ L
    rw [hW, hfive] at h
    change (Lᶜ : Finset W).card + 5 = n
    rw [card_compl, hW, hfive]
    omega
  have hL₅ : Fintype.card L = 5 := (Fintype.card_coe L).trans hfive
  have leafParent (l : L) : ∃ p : A, ∀ z, D.Adj l.1 z ∨ D.Adj z l.1 → z = p.1 := by
    have hl := (hL l.1).mp l.2
    obtain ⟨p, hp⟩ := card_eq_one.mp hl
    have hp' : p ∈ ({z | D.Adj l.1 z ∨ D.Adj z l.1} : Finset W) := hp.symm ▸ mem_singleton_self p
    have hpa := (mem_filter.mp hp').2
    have hnL : p ∉ L := fun h =>
      leaf_nbr_not_leaf D hD (by omega) l.1 p hl hpa ((hL p).mp h)
    refine ⟨⟨p, mem_compl.mpr hnL⟩, fun z hz => ?_⟩
    exact mem_singleton.mp (hp ▸ mem_filter.mpr ⟨mem_univ z, hz⟩)
  choose pa hpa using leafParent
  let dir (l : L) := decide (D.Adj (pa l).1 l.1)
  have hdir (l : L) : dir l = true ↔ D.Adj (pa l).1 l.1 := by simp [dir]
  obtain ⟨r, b, hr⟩ := choose_root pa dir hL₅
  obtain ⟨x, hx⟩ := along_out_ge (by omega) hG hV b
  let R := group pa dir r b
  let M : Finset L := univ \ R
  have hR : R.card ≤ 5 := by simpa [hL₅] using card_le_univ R
  have hMR : M.card + R.card = 5 := by
    rw [show M = univ \ R from rfl, card_sdiff_of_subset (subset_univ R), card_univ, hL₅]
    omega
  obtain ⟨T, hT, hO⟩ := id hD
  let DA : Digraph A := ⟨fun u v => D.Adj u.1 v.1⟩
  have hOA : DA.IsOrientation (T.induce (A : Set W)) :=
    ⟨fun u v h => hO.1 _ _ h, fun u v h => hO.2 _ _ h⟩
  have : Nonempty A := ⟨r⟩
  obtain ⟨D', hle, hD'⟩ := exists_orientedTree_of_acyclic DA (hT.isAcyclic.induce _) hOA
  have hdeg (v : V) : n - 4 ≤ #{u | G.Adj v u} ∧ n - 4 ≤ #{u | G.Adj u v} := by
    obtain ⟨ho, hi⟩ := hd v
    exact ⟨by omega, by omega⟩
  have greedy : ∃ f : D' →g G, Function.Injective f ∧ f r = x :=
    embeds_rooted_of_minDeg_ge A.card (by omega) D' (Fintype.card_coe A) hD'
      r G hG.1 (n - 4) (by omega) hdeg x
  have greedy_pair (B : Finset A) (hB : 1 < B.card) :
      ∃ f g : D' →g G, Function.Injective f ∧ Function.Injective g ∧ f r = x ∧ g r = x ∧
        ∃ a ∈ B, f a ≠ g a ∧ ∀ v ∈ B, v ≠ a → f v = g v := by
    have hB' : (B.erase r).Nonempty := card_pos.mp (by
      have := (pred_card_le_card_erase : B.card - 1 ≤ (B.erase r).card)
      omega)
    obtain ⟨f, g, hf, hg, hfr, hgr, a, ha, hne, hEq⟩ :=
      rooted_two G hG.1 (n - 4) hdeg A.card (by omega) D' (Fintype.card_coe A) hD'
        r x (B.erase r) hB' (notMem_erase r B)
    refine ⟨f, g, hf, hg, hfr, hgr, a, (mem_erase.mp ha).2, hne, fun v hv hne' => ?_⟩
    by_cases h : v = r
    · subst v
      exact hfr.trans hgr.symm
    · exact hEq v (mem_erase.mpr ⟨h, hv⟩) hne'
  by_contra hno
  have hall_failure (f : D' →g G) (hfi : Function.Injective f) (hfr : f r = x) :
      ∃ s : Finset L, s ⊆ M ∧ (s.biUnion (candidates G pa dir f)).card < s.card ∧
        2 ≤ (s.biUnion (candidates G pa dir f)).card ∧
        ∀ l ∈ s, #{y ∈ univ.image (f : A → V) | (along G (dir l)).Adj y (f (pa l))} + 2 ≤
          (candidates G pa dir f l).card := by
    have hfail : ¬ ∀ s : Finset L, s.card ≤ (s.biUnion (candidates G pa dir f)).card :=
      fun hhall => hno (attach_of_hall hD L pa hpa dir hdir f hfi
        (fun a a' h => f.map_adj' (hle a a' h)) hhall)
    push Not at hfail
    obtain ⟨s, hs⟩ := hfail
    have himage : (univ.image (f : A → V)).card + 5 = n := by
      rw [card_image_of_injective _ hfi, card_univ, Fintype.card_coe]
      exact hAc
    have hsmall (l : L) (_ : l ∈ s) := candidate_bound hG hd himage (pa := pa) (dir := dir) l
    have hsL : s.card ≤ 5 := by simpa [hL₅] using card_le_univ s
    have hU (l : L) (hl : l ∈ s) :=
      card_le_card (subset_biUnion_of_mem (candidates G pa dir f) hl)
    have hsM : s ⊆ M := by
      intro l hl
      refine mem_sdiff.mpr ⟨mem_univ _, fun hlR => ?_⟩
      obtain ⟨he, hsign⟩ := (mem_filter.mp hlR).2
      have h := degree_split (along_tournament hG (dir l)) (univ.image (f : A → V))
        (mem_image_of_mem (f : A → V) (mem_univ (pa l)))
      change _ + _ + 1 = _ + (candidates G pa dir f l).card at h
      rw [he, hsign, hfr] at h
      have := hU l hl
      omega
    obtain ⟨l, hl⟩ := card_pos.mp (by omega : 0 < s.card)
    exact ⟨s, hsM, hs, (by have := hU l hl; have := hsmall l hl; omega), hsmall⟩
  rcases hr with h₃ | ⟨h₂, hJ⟩ | ⟨h₁, hJ, c, hc⟩
  · obtain ⟨f, hf, hfr⟩ := greedy
    obtain ⟨s, hsM, hlt, hU, _⟩ := hall_failure f hf hfr
    have := card_le_card hsM
    change 3 ≤ R.card at h₃
    omega
  · -- Three obstructed leaves with two candidates must include both directions.
    have hMc : M.card = 3 := by change R.card = 2 at h₂; omega
    have analyze (f : D' →g G) (hf : Function.Injective f) (hfr : f r = x) :
        (M.biUnion (candidates G pa dir f)).card = 2 ∧
        ∀ l ∈ M, #{y ∈ univ.image (f : A → V) | (along G (dir l)).Adj y (f (pa l))} + 2 ≤
          (candidates G pa dir f l).card := by
      obtain ⟨s, hsM, hlt, hU, hsmall⟩ := hall_failure f hf hfr
      have hle := card_le_card hsM
      have he := eq_of_subset_of_card_le hsM (by omega)
      subst s
      exact ⟨by omega, hsmall⟩
    obtain ⟨f₀, hf₀, hr₀⟩ := greedy
    obtain ⟨hU₀, hs₀⟩ := analyze f₀ hf₀ hr₀
    have hside (d : Bool) : (side dir M d).card ≤ 2 := by
      have hh := parents_dom_bound hG M hs₀ d
      have hm := group_bound hf₀ hJ M d
      rw [hU₀] at hh
      omega
    have hpart := side_card dir M true
    have htrue := hside true
    have hfalse := hside false
    change (side dir M true).card + (side dir M false).card = M.card at hpart
    obtain ⟨l₁, hl₁⟩ := card_pos.mp (by omega : 0 < (side dir M true).card)
    obtain ⟨l₂, hl₂⟩ := card_pos.mp (by omega : 0 < (side dir M false).card)
    obtain ⟨hl₁M, hd₁⟩ := mem_filter.mp hl₁
    obtain ⟨hl₂M, hd₂⟩ := mem_filter.mp hl₂
    have pair (f : D' →g G) (hf : Function.Injective f) (hfr : f r = x) :
        complementary (along G true) (f (pa l₁)) (f (pa l₂)) := by
      obtain ⟨hU, hs⟩ := analyze f hf hfr
      exact complementary_of_hall_two hG M hs hU hl₁M hl₂M hd₁ hd₂
    have hne : pa l₁ ≠ pa l₂ := fun h => hG.1 _ (h ▸ (pair f₀ hf₀ hr₀).1)
    let B : Finset A := {pa l₁, pa l₂}
    have hB : 1 < B.card := one_lt_card.mpr ⟨pa l₁, by simp [B], pa l₂, by simp [B], hne⟩
    obtain ⟨f, g, hf, hg, hfr, hgr, a, ha, hneq, hEq⟩ := greedy_pair B hB
    have hp := pair f hf hfr
    have hq := pair g hg hgr
    simp only [B, mem_insert, mem_singleton] at ha
    rcases ha with he | he
    · subst a
      rw [← hEq (pa l₂) (by simp [B]) hne.symm] at hq
      exact hneq (complementary_left_unique (along_tournament hG true) hp hq)
    · subst a
      rw [← hEq (pa l₁) (by simp [B]) hne] at hq
      exact hneq (complementary_right_unique (along_tournament hG true) hp hq)
  · -- The majority direction contributes three distinct parents to a Hall obstruction.
    have hMc : M.card = 4 := by change R.card = 1 at h₁; omega
    change (side dir M (!c)).card ≤ 1 at hc
    have analyze (f : D' →g G) (hf : Function.Injective f) (hfr : f r = x) :
        cyclicModule (along G c) (parentImages pa dir f M c) := by
      obtain ⟨s, hsM, hlt, hU, hsmall⟩ := hall_failure f hf hfr
      have hle := card_le_card hsM
      have hsF : 3 ≤ (s.biUnion (candidates G pa dir f)).card := by
        by_contra h
        have h₂ : (s.biUnion (candidates G pa dir f)).card = 2 := by omega
        have hP := parents_dom_bound hG s hsmall c
        have hQ := parents_dom_bound hG s hsmall (!c)
        rw [h₂] at hP hQ
        have hP' := group_bound hf hJ s c
        have hQ' := group_bound hf hJ s (!c)
        have hsum := side_card dir s c
        omega
      have he := eq_of_subset_of_card_le hsM (by omega)
      subst s
      have h₃ : (M.biUnion (candidates G pa dir f)).card = 3 := by omega
      have hP := parents_dom_bound hG M hsmall c
      rw [h₃] at hP
      have hP' := group_bound hf hJ M c
      have hp := side_card dir M c
      exact cyclicModule_of_hall_three hG M hsmall h₃ c (by omega)
    let B : Finset A := (side dir M c).image pa
    have himg (f : D' →g G) : B.image (f : A → V) = parentImages pa dir f M c := by
      dsimp only [B]
      rw [image_image]
      rfl
    obtain ⟨f₀, hf₀, hr₀⟩ := greedy
    have hB : B.card = 3 := by
      have hc' := (analyze f₀ hf₀ hr₀).1
      rwa [← himg f₀, card_image_of_injective _ hf₀] at hc'
    obtain ⟨f, g, hf, hg, hfr, hgr, a, ha, hne, hEq⟩ := greedy_pair B (by omega)
    have hsub : 1 < (B.erase a).card := by
      have := card_erase_add_one ha
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hsub
    obtain ⟨hpa, hpB⟩ := mem_erase.mp hp
    obtain ⟨hqa, hqB⟩ := mem_erase.mp hq
    have hcF := analyze f hf hfr
    have hcG := analyze g hg hgr
    rw [← himg f] at hcF
    rw [← himg g] at hcG
    have hmemF (a : A) (ha : a ∈ B) : f a ∈ B.image (f : A → V) := mem_image_of_mem _ ha
    have hmemG (a : A) (ha : a ∈ B) : g a ∈ B.image (g : A → V) := mem_image_of_mem _ ha
    have hsame := cyclicModule_unique (along_tournament hG c) hcF hcG (fun he => hpq (hf he))
      (hmemF p hpB) (hmemF q hqB) ((hEq p hpB hpa).symm ▸ hmemG p hpB)
      ((hEq q hqB hqa).symm ▸ hmemG q hqB)
    obtain ⟨z, hz, he⟩ := mem_image.mp (hsame ▸ hmemF a ha)
    by_cases h : z = a
    · subst z
      exact hne he.symm
    · exact h (hf ((hEq z hz h).trans he))

end OMA.SumnerFiveLeaves

open Finset in
theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn _ W _ _ D _ hW hD hL _ V _ _ G _ hV hG _ _ _ hb _
  let L : Finset W := {w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  refine OMA.SumnerFiveLeaves.embeds_five_leaves hn D hW hD L (fun w => by simp [L]) hL G hV hG
    (fun x => ⟨(hb x).1, ?_⟩)
  have h := OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.out_add_in hG x
  have h' := (hb x).2
  rw [hV] at h
  omega
