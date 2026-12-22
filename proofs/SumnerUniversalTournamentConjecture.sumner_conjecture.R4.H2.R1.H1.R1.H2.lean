import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
Reduction SumnerUniversalTournamentConjecture.sumner_conjecture.R4.H2.R1.H1.R1.H2.R1: refined leaf
matching in the band. Credit: @Stefano299. The rooted greedy embedding `embeds_rooted_of_minDeg_ge`
and the small tournament lemmas before it are copied from the merged proof of R1.H2.

R4.H2.R1.H1.R1.H2 is the open core of Sumner's conjecture with the induction hypothesis, for
tournaments whose out-degrees all lie in `[n - 4, n + 1]` (one of them at an end of the band) where no
vertex or arc split applies.

**Theorem (proved here, `rh_embed`, no induction needed).** If every out-degree and every in-degree
of a tournament on `2n - 2` vertices is at least `n - 4`, it contains every oriented tree on `n`
vertices with at least 7 leaves.
Proof: delete the `k` leaves; send a parent `q` with the largest number `J` of same-type leaves
(out-leaves, after reversing if needed) to a vertex of out-degree at least `n - 1`, and embed the
rest greedily. If Hall's condition fails for a set `S` of leaves with `F < |S|` free neighbours,
`S` has no out-leaf of `q`, and every image `y` of a parent of an out-leaf of `S` has at most
`F + 3 - k` in-neighbours among the images (its free out-neighbours lie among the `F`). So these
images span a subtournament with all in-degrees at most `r = F + 3 - k`, hence at most `2r + 1`
of them (domination count, `dom_count`); the same holds for parents of in-leaves. Thus
`F + 1 ≤ |S| ≤ min(k - J, J(4r + 2))`, which is impossible for `k ≥ 7`, except when `k = 7`, `J = 1`
and the tree has exactly 4 out-leaves; then the reversed orientation (3 out-leaves) works.

**H1**: the same core with exactly 5 leaves (so `n ≤ 11`). **H2**: exactly 6 leaves (so
`11 ≤ n ≤ 14`).
-/

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture
open OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4

def H1 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} = 5 → n ≤ 11 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ ψ : W → V, ∃ ρ : W → ℕ, ∃ X : ℕ → Finset V, 0 < #{w | ρ w = 0} ∧ #{w | ρ w = 0} ≤ 2 ∧
          (∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
            (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
            (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y))) ∧
          (∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) ∧ (∀ x i, ρ x = 0 → ψ x ∉ X i) ∧
          (∀ i j, X i = X j ∨ Disjoint (X i) (X j)) ∧
          ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
            #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card) →
        (∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ #{u | G.Adj x u} ≤ n + 1) →
        (∃ x : V, #{u | G.Adj x u} + 3 < n ∨ n < #{u | G.Adj x u}) →
        Embeds D G

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n →
    (∀ m, 2 ≤ m → m < n →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          Fintype.card V = 2 * m - 2 → G.IsTournament → Embeds D G) →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} = 6 → 11 ≤ n → n ≤ 14 →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament →
        (∀ S : Finset V, S.card ≤ 1 → ∀ V1 : Finset V, Disjoint S V1 → V1.Nonempty →
          (S ∪ V1) ≠ Finset.univ → ∃ u ∈ V1, ∃ v, v ∉ S ∧ v ∉ V1 ∧ G.Adj v u) →
        (∃ v : V, #{u | G.Adj v u} ≠ n - 1 ∧ #{u | G.Adj v u} ≠ n - 2) →
        (¬ ∃ ψ : W → V, ∃ ρ : W → ℕ, ∃ X : ℕ → Finset V, 0 < #{w | ρ w = 0} ∧ #{w | ρ w = 0} ≤ 2 ∧
          (∀ x y, D.Adj x y → (ρ x = 0 → ρ y = 0 → G.Adj (ψ x) (ψ y)) ∧
            (0 < ρ x → 0 < ρ y → ρ x = ρ y) ∧ (ρ x = 0 → 0 < ρ y → ∀ h ∈ X (ρ y), G.Adj (ψ x) h) ∧
            (0 < ρ x → ρ y = 0 → ∀ h ∈ X (ρ x), G.Adj h (ψ y))) ∧
          (∀ x y, ρ x = 0 → ρ y = 0 → ψ x = ψ y → x = y) ∧ (∀ x i, ρ x = 0 → ψ x ∉ X i) ∧
          (∀ i j, X i = X j ∨ Disjoint (X i) (X j)) ∧
          ∀ i, 0 < i → #{w | 0 < ρ w ∧ ρ w < i ∧ X (ρ w) = X i} + 2 * #{w | ρ w = i} ≤ (X i).card + 2 ∧
            #{w | 0 < ρ w ∧ ρ w ≤ i ∧ X (ρ w) = X i} ≤ (X i).card) →
        (∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ #{u | G.Adj x u} ≤ n + 1) →
        (∃ x : V, #{u | G.Adj x u} + 3 < n ∨ n < #{u | G.Adj x u}) →
        Embeds D G

lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

-- Every oriented tree on m vertices (1 <= m <= d + 1) embeds into any irreflexive digraph G
-- with min(outdeg, indeg) >= d, sending a prescribed root r to ANY prescribed vertex v0!
lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · -- Base case: |W| = 1, every vertex equals r!
      subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w
        by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · -- Inductive step: |W| = m' + 1 >= 2. Pick a leaf l != r!
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      -- Unique neighbor p of l in T
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      -- Remove l: T' = T.induce {l}ᶜ is a tree on m' vertices containing r and p!
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l)) ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      -- Choose image z of l in N+(f' p) \ img or N-(f' p) \ img!
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal
          have hbp : b = p := hl_uniq b (hO.1 a b hab)
          subst hbp
          simp only [f, hbl, ↓reduceDIte]
          exact hz_in hab
        · subst hbl
          have hap : a = p := hl_uniq a (hO.1 a b hab).symm
          subst hap
          simp only [f, hal, ↓reduceDIte]
          exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]
          exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]
        exact hf'_r

-- Reid-Wormald Theorem (1983): Every oriented tree on n >= 2 vertices embeds in every
-- near-regular tournament on 2n - 2 vertices!

lemma out_add_in {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (x : V) :
    #{u | G.Adj x u} + #{u | G.Adj u x} = Fintype.card V - 1 := by
  classical
  have hdisj : Disjoint ({u | G.Adj x u} : Finset V) ({u | G.Adj u x} : Finset V) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact not_adj_rev_tourn hG h1 h2
  have hun : ({u | G.Adj x u} : Finset V) ∪ ({u | G.Adj u x} : Finset V) = univ.erase x := by
    ext u; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro (h | h)
      · exact (ne_of_adj_tourn hG h).symm
      · exact ne_of_adj_tourn hG h
    · intro hne; exact adj_or_rev_tourn hG (Ne.symm hne)
  rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem (mem_univ _), card_univ]

lemma exists_out_ge {n : ℕ} (hn : 2 ≤ n) {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (hV : Fintype.card V = 2 * n - 2) :
    ∃ x, n - 1 ≤ #{u | G.Adj x u} := by
  classical
  by_contra hcon
  push Not at hcon
  have hsum : ∑ x : V, #{u | G.Adj x u} = ∑ x : V, #{u | G.Adj u x} := by
    simp only [card_filter]
    exact Finset.sum_comm
  have h1 : ∑ x : V, #{u | G.Adj x u} ≤ ∑ _x : V, (n - 2) :=
    sum_le_sum (fun x _ => by have := hcon x; omega)
  have h2 : ∑ _x : V, (n - 1) ≤ ∑ x : V, #{u | G.Adj u x} :=
    sum_le_sum (fun x _ => by have := hcon x; have := out_add_in hG x; omega)
  simp only [sum_const, card_univ, smul_eq_mul] at h1 h2
  have hpos : 0 < Fintype.card V := by omega
  have := Nat.le_of_mul_le_mul_left (h2.trans (hsum ▸ h1)) hpos
  omega

lemma leaf_nbr_not_leaf {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hD : IsOrientedTree D) (hn : 3 ≤ Fintype.card W) (l p : W)
    (hl : #{z | D.Adj l z ∨ D.Adj z l} = 1) (hlp : D.Adj l p ∨ D.Adj p l) :
    #{z | D.Adj p z ∨ D.Adj z p} ≠ 1 := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  intro hp
  have hTadj : ∀ u v, T.Adj u v → (D.Adj u v ∨ D.Adj v u) := by
    intro u v h
    by_cases h' : D.Adj u v
    · exact Or.inl h'
    · exact Or.inr (not_not.mp ((hO.2 u v h).not.mp h'))
  have huniq : ∀ a b, #{z | D.Adj a z ∨ D.Adj z a} = 1 → (D.Adj a b ∨ D.Adj b a) →
      ∀ z, (D.Adj a z ∨ D.Adj z a) → z = b := by
    intro a b ha hab z hz
    obtain ⟨c, hc⟩ := card_eq_one.mp ha
    have h1 : z ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hz⟩
    have h2 : b ∈ ({c} : Finset W) := hc ▸ mem_filter.mpr ⟨mem_univ _, hab⟩
    rw [mem_singleton] at h1 h2; rw [h1, h2]
  have hclosed : ∀ u v (w : T.Walk u v), (u = l ∨ u = p) → (v = l ∨ v = p) := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons a b c h w ih =>
      intro hu; apply ih
      rcases hu with rfl | rfl
      · exact Or.inr (huniq a p hl hlp b (hTadj _ _ h))
      · exact Or.inl (huniq a l hp hlp.symm b (hTadj _ _ h))
  have hne : ((univ : Finset W) \ {l, p}).Nonempty := by
    rw [← card_pos]
    have := card_le_two (a := l) (b := p)
    have h3 := le_card_sdiff ({l, p} : Finset W) (univ : Finset W)
    rw [card_univ] at h3
    omega
  obtain ⟨w, hw⟩ := hne
  obtain ⟨wk⟩ := hT.connected.preconnected l w
  have := hclosed l w wk (Or.inl rfl)
  simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and] at hw
  exact hw this


lemma dom_count {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsTournament) (X : Finset V) (r : ℕ)
    (h : (∀ y ∈ X, #{u ∈ X | G.Adj u y} ≤ r) ∨ (∀ y ∈ X, #{u ∈ X | G.Adj y u} ≤ r)) :
    X.card ≤ 2 * r + 1 := by
  classical
  have htot : ∀ y ∈ X, #{u ∈ X | G.Adj u y} + #{u ∈ X | G.Adj y u} = X.card - 1 := by
    intro y hy
    have hdisj : Disjoint (X.filter (fun u => G.Adj u y)) (X.filter (fun u => G.Adj y u)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact not_adj_rev_tourn hG (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hun : X.filter (fun u => G.Adj u y) ∪ X.filter (fun u => G.Adj y u) = X.erase y := by
      ext u; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
        · exact ⟨ne_of_adj_tourn hG h, hu⟩
        · exact ⟨(ne_of_adj_tourn hG h).symm, hu⟩
      · rintro ⟨hne, hu⟩
        rcases adj_or_rev_tourn hG hne with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
    rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem hy]
  have hsum : ∑ y ∈ X, #{u ∈ X | G.Adj u y} = ∑ y ∈ X, #{u ∈ X | G.Adj y u} := by
    simp only [card_filter]; exact Finset.sum_comm
  have hS : ∑ y ∈ X, (#{u ∈ X | G.Adj u y} + #{u ∈ X | G.Adj y u}) = X.card * (X.card - 1) := by
    rw [sum_congr rfl htot, sum_const, smul_eq_mul]
  rw [sum_add_distrib] at hS
  have hle : ∑ y ∈ X, #{u ∈ X | G.Adj u y} ≤ X.card * r := by
    rcases h with h | h
    · calc _ ≤ ∑ _y ∈ X, r := sum_le_sum h
        _ = X.card * r := by rw [sum_const, smul_eq_mul]
    · rw [hsum]
      calc _ ≤ ∑ _y ∈ X, r := sum_le_sum h
        _ = X.card * r := by rw [sum_const, smul_eq_mul]
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  have hpos : 0 < X.card := card_pos.mpr hne
  have h2 : X.card * (X.card - 1) ≤ X.card * (2 * r) := by
    rw [← hsum] at hS
    have : X.card * (2 * r) = 2 * (X.card * r) := by ring
    rw [this]; omega
  have := Nat.le_of_mul_le_mul_left h2 hpos
  omega

theorem rh_embed_out {n : ℕ} (hn : 3 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4)
    (L : Finset W) (hk : 7 ≤ L.card) (par : W → W)
    (hpar : ∀ l ∈ L, (D.Adj l (par l) ∨ D.Adj (par l) l) ∧ par l ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = par l)
    (q0 : W) (hq0 : q0 ∉ L) (hJ1 : 1 ≤ #{l ∈ L | D.Adj q0 l})
    (hJ : ∀ w, #{l ∈ L | D.Adj w l} ≤ #{l ∈ L | D.Adj q0 l} ∧
      #{l ∈ L | D.Adj l w} ≤ #{l ∈ L | D.Adj q0 l})
    (hk7 : #{l ∈ L | D.Adj q0 l} = 1 → L.card = 7 → #{l ∈ L | ∃ z, D.Adj z l} ≠ 4) :
    Embeds D G := by
  classical
  obtain ⟨J, hJdef⟩ : ∃ J, J = #{l ∈ L | D.Adj q0 l} := ⟨_, rfl⟩
  rw [← hJdef] at hJ1 hJ hk7
  obtain ⟨T, hT, hO⟩ := hD
  obtain ⟨A, hAdef⟩ : ∃ A : Finset W, A = Lᶜ := ⟨_, rfl⟩
  have hmemA : ∀ w, w ∈ A ↔ w ∉ L := by intro w; rw [hAdef, mem_compl]
  have hAL : A.card + L.card = n := by
    rw [hAdef, card_compl, hW]; have := card_le_univ L; rw [hW] at this; omega
  have hq0A : q0 ∈ A := (hmemA q0).mpr hq0
  have hA1 : 1 ≤ A.card := card_pos.mpr ⟨q0, hq0A⟩
  obtain ⟨x, hx⟩ := exists_out_ge (by omega) hG hV
  let DA : Digraph A := ⟨fun a b => D.Adj a.1 b.1⟩
  let TA : SimpleGraph A := T.induce (A : Set W)
  have hTA : TA.IsAcyclic := hT.isAcyclic.induce _
  have hOA : DA.IsOrientation TA := ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
  have : Nonempty A := ⟨⟨q0, hq0A⟩⟩
  obtain ⟨DA', hle, hDA'⟩ := exists_orientedTree_of_acyclic DA hTA hOA
  obtain ⟨f, hfinj, hfr⟩ := embeds_rooted_of_minDeg_ge A.card (card_pos.mpr ⟨q0, hq0A⟩)
    DA' (Fintype.card_coe A) hDA' ⟨q0, hq0A⟩ G (fun v => hG.1 v) (n - 4) (by omega)
    (fun v => ⟨by have := (hb v).1; omega, by have := (hb v).2; omega⟩) x
  have fadj : ∀ a b : A, D.Adj a.1 b.1 → G.Adj (f a) (f b) := fun a b h => f.map_adj' (hle a b h)
  obtain ⟨P, hPdef⟩ : ∃ P : Finset V, P = univ.filter (fun y => ∀ a : A, f a ≠ y) := ⟨_, rfl⟩
  obtain ⟨Im, hImdef⟩ : ∃ Im : Finset V, Im = univ.image (fun a : A => f a) := ⟨_, rfl⟩
  have hImc : Im.card = A.card := by
    rw [hImdef, card_image_of_injective _ hfinj, card_univ, Fintype.card_coe]
  have hmemIm : ∀ a : A, f a ∈ Im := fun a => by rw [hImdef]; exact mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hmemP : ∀ y, y ∈ P ↔ ∀ a : A, f a ≠ y := by intro y; rw [hPdef]; simp
  have hsplit_out : ∀ a : A, #{y | G.Adj (f a) y} ≤
      (P.filter (fun y => G.Adj (f a) y)).card + (Im.filter (fun y => G.Adj (f a) y)).card := by
    intro a
    have hsub : ({y | G.Adj (f a) y} : Finset V) ⊆
        P.filter (fun y => G.Adj (f a) y) ∪ Im.filter (fun y => G.Adj (f a) y) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      by_cases hP : ∀ b : A, f b ≠ y
      · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
      · push Not at hP; obtain ⟨b, hb'⟩ := hP
        exact mem_union_right _ (mem_filter.mpr ⟨hb' ▸ hmemIm b, hy⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hsplit_in : ∀ a : A, #{y | G.Adj y (f a)} ≤
      (P.filter (fun y => G.Adj y (f a))).card + (Im.filter (fun y => G.Adj y (f a))).card := by
    intro a
    have hsub : ({y | G.Adj y (f a)} : Finset V) ⊆
        P.filter (fun y => G.Adj y (f a)) ∪ Im.filter (fun y => G.Adj y (f a)) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      by_cases hP : ∀ b : A, f b ≠ y
      · exact mem_union_left _ (mem_filter.mpr ⟨(hmemP y).mpr hP, hy⟩)
      · push Not at hP; obtain ⟨b, hb'⟩ := hP
        exact mem_union_right _ (mem_filter.mpr ⟨hb' ▸ hmemIm b, hy⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hImtot : ∀ a : A, (Im.filter (fun y => G.Adj (f a) y)).card +
      (Im.filter (fun y => G.Adj y (f a))).card + 1 = A.card := by
    intro a
    have hdisj : Disjoint (Im.filter (fun y => G.Adj (f a) y)) (Im.filter (fun y => G.Adj y (f a))) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact not_adj_rev_tourn hG (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hun : Im.filter (fun y => G.Adj (f a) y) ∪ Im.filter (fun y => G.Adj y (f a)) =
        Im.erase (f a) := by
      ext u; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hu, h⟩ | ⟨hu, h⟩)
        · exact ⟨(ne_of_adj_tourn hG h).symm, hu⟩
        · exact ⟨ne_of_adj_tourn hG h, hu⟩
      · rintro ⟨hne, hu⟩
        rcases adj_or_rev_tourn hG (Ne.symm hne) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
    rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem (hmemIm a), hImc]
    omega
  -- Hall
  have hparA : ∀ l : L, par l.1 ∈ A := fun l => (hmemA _).mpr (hpar l.1 l.2).2.1
  let pa : L → A := fun l => ⟨par l.1, hparA l⟩
  let t : L → Finset V := fun l => if D.Adj (par l.1) l.1 then P.filter (fun y => G.Adj (f (pa l)) y)
    else P.filter (fun y => G.Adj y (f (pa l)))
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
  have hq0par : ∀ l ∈ L, D.Adj q0 l → par l = q0 := fun l hl h => ((hpar l hl).2.2 q0 (Or.inr h)).symm
  have hcardsub : ∀ (s : Finset L) (p : W → Prop) [DecidablePred p], (∀ l ∈ s, p l.1) →
      s.card ≤ (L.filter p).card := by
    intro s p _ hp
    have := card_le_card (show s.map (Function.Embedding.subtype _) ⊆ L.filter p from by
      intro w hw
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hw
      exact mem_filter.mpr ⟨l.2, hp l hl⟩)
    rwa [card_map] at this
  obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
    · simp
    have hsL : s.card ≤ L.card := by have := card_le_univ s; rwa [Fintype.card_coe] at this
    by_cases hgood : ∃ l ∈ s, D.Adj q0 l.1
    · obtain ⟨l, hls, hlo⟩ := hgood
      have h1 := card_le_card (subset_biUnion_of_mem t hls)
      have hlp : par l.1 = q0 := hq0par l.1 l.2 hlo
      have hfl : f (pa l) = x := by
        rw [show pa l = ⟨q0, hq0A⟩ from Subtype.ext hlp, hfr]
      have ho : D.Adj (par l.1) l.1 := by rw [hlp]; exact hlo
      have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      have h2 := hsplit_out (pa l)
      have h3 := hImtot (pa l)
      rw [ht] at h1
      rw [hfl] at h1 h2 h3
      omega
    · push Not at hgood
      by_contra hlt
      push Not at hlt
      obtain ⟨NF, hNF⟩ : ∃ NF, NF = (s.biUnion t).card := ⟨_, rfl⟩
      rw [← hNF] at hlt
      obtain ⟨so, hso⟩ : ∃ so : Finset L, so = s.filter (fun l => D.Adj (par l.1) l.1) := ⟨_, rfl⟩
      obtain ⟨si, hsi⟩ : ∃ si : Finset L, si = s.filter (fun l => ¬ D.Adj (par l.1) l.1) := ⟨_, rfl⟩
      have hsosi : so.card + si.card = s.card := by
        rw [hso, hsi]; exact card_filter_add_card_filter_not _
      obtain ⟨Ps, hPs⟩ : ∃ Ps : Finset V, Ps = so.image (fun l => f (pa l)) := ⟨_, rfl⟩
      obtain ⟨Qs, hQs⟩ : ∃ Qs : Finset V, Qs = si.image (fun l => f (pa l)) := ⟨_, rfl⟩
      have hPsIm : Ps ⊆ Im := by
        rw [hPs]; intro y hy; obtain ⟨l, -, rfl⟩ := mem_image.mp hy; exact hmemIm _
      have hQsIm : Qs ⊆ Im := by
        rw [hQs]; intro y hy; obtain ⟨l, -, rfl⟩ := mem_image.mp hy; exact hmemIm _
      have hPin : ∀ y ∈ Ps, #{u ∈ Ps | G.Adj u y} + L.card ≤ NF + 3 := by
        intro y hy
        rw [hPs] at hy
        obtain ⟨l1, hl1, rfl⟩ := mem_image.mp hy
        rw [hso, mem_filter] at hl1
        have ht : t l1 = P.filter (fun y => G.Adj (f (pa l1)) y) := if_pos hl1.2
        have h1 := card_le_card (subset_biUnion_of_mem t hl1.1)
        rw [ht, ← hNF] at h1
        have h2 := hsplit_out (pa l1)
        have h3 := hImtot (pa l1)
        have h4 : #{u ∈ Ps | G.Adj u (f (pa l1))} ≤ (Im.filter (fun u => G.Adj u (f (pa l1)))).card :=
          card_le_card (filter_subset_filter _ hPsIm)
        have h5 := (hb (f (pa l1))).1
        omega
      have hQout : ∀ y ∈ Qs, #{u ∈ Qs | G.Adj y u} + L.card ≤ NF + 3 := by
        intro y hy
        rw [hQs] at hy
        obtain ⟨l1, hl1, rfl⟩ := mem_image.mp hy
        rw [hsi, mem_filter] at hl1
        have ht : t l1 = P.filter (fun y => G.Adj y (f (pa l1))) := if_neg hl1.2
        have h1 := card_le_card (subset_biUnion_of_mem t hl1.1)
        rw [ht, ← hNF] at h1
        have h2 := hsplit_in (pa l1)
        have h3 := hImtot (pa l1)
        have h4 : #{u ∈ Qs | G.Adj (f (pa l1)) u} ≤ (Im.filter (fun u => G.Adj (f (pa l1)) u)).card :=
          card_le_card (filter_subset_filter _ hQsIm)
        have h5 := (hb (f (pa l1))).2
        omega
      have hPc : so.card = 0 ∨ (L.card ≤ NF + 3 ∧ Ps.card ≤ 2 * (NF + 3 - L.card) + 1) := by
        rcases so.eq_empty_or_nonempty with h | ⟨l1, hl1⟩
        · left; rw [h]; rfl
        · right
          have hy : f (pa l1) ∈ Ps := by rw [hPs]; exact mem_image_of_mem _ hl1
          have := hPin _ hy
          refine ⟨by omega, dom_count hG Ps _ (Or.inl fun y hy => ?_)⟩
          have := hPin y hy; omega
      have hQc : si.card = 0 ∨ (L.card ≤ NF + 3 ∧ Qs.card ≤ 2 * (NF + 3 - L.card) + 1) := by
        rcases si.eq_empty_or_nonempty with h | ⟨l1, hl1⟩
        · left; rw [h]; rfl
        · right
          have hy : f (pa l1) ∈ Qs := by rw [hQs]; exact mem_image_of_mem _ hl1
          have := hQout _ hy
          refine ⟨by omega, dom_count hG Qs _ (Or.inr fun y hy => ?_)⟩
          have := hQout y hy; omega
      have hsoJ : so.card ≤ J * Ps.card := by
        rw [hPs]
        apply card_le_mul_card_image
        intro y hy
        obtain ⟨l1, -, rfl⟩ := mem_image.mp hy
        calc #{a ∈ so | f (pa a) = f (pa l1)} ≤ #{l ∈ L | D.Adj (par l1.1) l} :=
              hcardsub _ _ (fun l hl => by
                rw [mem_filter] at hl
                obtain ⟨hlso, heq⟩ := hl
                have hpaeq : par l.1 = par l1.1 := congrArg Subtype.val (hfinj heq)
                rw [hso, mem_filter] at hlso
                rw [← hpaeq]; exact hlso.2)
          _ ≤ J := (hJ _).1
      have hsiJ : si.card ≤ J * Qs.card := by
        rw [hQs]
        apply card_le_mul_card_image
        intro y hy
        obtain ⟨l1, -, rfl⟩ := mem_image.mp hy
        calc #{a ∈ si | f (pa a) = f (pa l1)} ≤ #{l ∈ L | D.Adj l (par l1.1)} :=
              hcardsub _ _ (fun l hl => by
                rw [mem_filter] at hl
                obtain ⟨hlsi, heq⟩ := hl
                have hpaeq : par l.1 = par l1.1 := congrArg Subtype.val (hfinj heq)
                rw [hsi, mem_filter] at hlsi
                rw [← hpaeq]; exact (hpar l.1 l.2).1.resolve_right hlsi.2)
          _ ≤ J := (hJ _).2
      have hso2 : so.card + J ≤ #{l ∈ L | ∃ z, D.Adj z l} := by
        have e1 := card_filter_add_card_filter_not (s := L.filter (fun l => ∃ z, D.Adj z l))
          (fun l => D.Adj q0 l)
        rw [filter_filter, filter_filter] at e1
        have e2 : L.filter (fun l => (∃ z, D.Adj z l) ∧ D.Adj q0 l) = L.filter (fun l => D.Adj q0 l) := by
          apply filter_congr; intro l _; exact ⟨fun h => h.2, fun h => ⟨⟨q0, h⟩, h⟩⟩
        rw [e2] at e1
        have e3 : so.card ≤ #{l ∈ L | (∃ z, D.Adj z l) ∧ ¬ D.Adj q0 l} := hcardsub so _ (fun l hl => by
          rw [hso, mem_filter] at hl
          exact ⟨⟨_, hl.2⟩, hgood l hl.1⟩)
        omega
      have hsi2 : si.card + #{l ∈ L | ∃ z, D.Adj z l} ≤ L.card := by
        have e1 := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
        have e3 : si.card ≤ #{l ∈ L | ¬ ∃ z, D.Adj z l} := hcardsub si _ (fun l hl => by
          rw [hsi, mem_filter] at hl
          rintro ⟨z, hz⟩
          have := (hpar l.1 l.2).2.2 z (Or.inr hz)
          rw [this] at hz; exact hl.2 hz)
        omega
      have hs0 : 1 ≤ s.card := card_pos.mpr ⟨l, hl⟩
      rcases (show J = 1 ∨ J = 2 ∨ 3 ≤ J by omega) with hJe | hJe | hJe
      · subst hJe
        have := hk7 rfl
        omega
      · subst hJe; omega
      · clear hsoJ hsiJ; omega)
  have hgP : ∀ l, g l ∈ P := by
    intro l; have := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1
    · have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      rw [ht] at this; exact (mem_filter.mp this).1
    · have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
      rw [ht] at this; exact (mem_filter.mp this).1
  have hgadj : ∀ l : L, (D.Adj (par l.1) l.1 → G.Adj (f (pa l)) (g l)) ∧
      (¬ D.Adj (par l.1) l.1 → G.Adj (g l) (f (pa l))) := by
    intro l
    have := hg_mem l
    by_cases ho : D.Adj (par l.1) l.1
    · have ht : t l = P.filter (fun y => G.Adj (f (pa l)) y) := if_pos ho
      rw [ht] at this
      exact ⟨fun _ => (mem_filter.mp this).2, fun h => absurd ho h⟩
    · have ht : t l = P.filter (fun y => G.Adj y (f (pa l))) := if_neg ho
      rw [ht] at this
      exact ⟨fun h => absurd h ho, fun _ => (mem_filter.mp this).2⟩
  let F : W → V := fun w => if hw : w ∈ L then g ⟨w, hw⟩ else f ⟨w, (hmemA w).mpr hw⟩
  refine ⟨⟨F, fun {u v} huv => ?_⟩, fun u v huv => ?_⟩
  · by_cases hu : u ∈ L
    · have hv : v = par u := (hpar u hu).2.2 v (Or.inl huv)
      have hvL : v ∉ L := hv ▸ (hpar u hu).2.1
      have hno : ¬ D.Adj (par u) u := by rw [← hv]; exact hnotboth u v huv
      have hpa : (⟨v, (hmemA v).mpr hvL⟩ : A) = pa ⟨u, hu⟩ := Subtype.ext hv
      simp only [F, hu, hvL, dif_pos, dif_neg, not_false_eq_true]
      rw [hpa]
      exact (hgadj ⟨u, hu⟩).2 hno
    · by_cases hv : v ∈ L
      · have hu' : u = par v := (hpar v hv).2.2 u (Or.inr huv)
        have hyes : D.Adj (par v) v := by rw [← hu']; exact huv
        have hpa : (⟨u, (hmemA u).mpr hu⟩ : A) = pa ⟨v, hv⟩ := Subtype.ext hu'
        simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true]
        rw [hpa]
        exact (hgadj ⟨v, hv⟩).1 hyes
      · simp only [F, hu, hv, dif_neg, not_false_eq_true]
        exact fadj ⟨u, (hmemA u).mpr hu⟩ ⟨v, (hmemA v).mpr hv⟩ huv
  · change F u = F v at huv
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · simp only [F, hu, hv, dif_pos] at huv
      exact congrArg Subtype.val (hg_inj huv)
    · exfalso; simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hgP ⟨u, hu⟩) ⟨v, (hmemA v).mpr hv⟩ huv.symm
    · exfalso; simp only [F, hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
      exact (hmemP _).mp (hgP ⟨v, hv⟩) ⟨u, (hmemA u).mpr hu⟩ huv
    · simp only [F, hu, hv, dif_neg, not_false_eq_true] at huv
      exact congrArg Subtype.val (hfinj huv)

theorem rh_embed {n : ℕ} (hn : 3 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (L : Finset W) (hL : ∀ w, w ∈ L ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1) (hk : 7 ≤ L.card)
    (hb : ∀ x : V, n ≤ #{u | G.Adj x u} + 4 ∧ n ≤ #{u | G.Adj u x} + 4) :
    Embeds D G := by
  classical
  have hleaf : ∀ l ∈ L, ∃ p, (D.Adj l p ∨ D.Adj p l) ∧ p ∉ L ∧
      ∀ z, (D.Adj l z ∨ D.Adj z l) → z = p := by
    intro l hl
    have hl' := (hL l).mp hl
    obtain ⟨a, ha⟩ := card_eq_one.mp hl'
    have hamem : a ∈ ({z | D.Adj l z ∨ D.Adj z l} : Finset W) := by rw [ha]; exact mem_singleton_self a
    have hadj : D.Adj l a ∨ D.Adj a l := (mem_filter.mp hamem).2
    refine ⟨a, hadj, fun haL => leaf_nbr_not_leaf D hD (by omega) l a hl' hadj ((hL a).mp haL), ?_⟩
    intro z hz
    have : z ∈ ({z | D.Adj l z ∨ D.Adj z l} : Finset W) := mem_filter.mpr ⟨mem_univ _, hz⟩
    rw [ha, mem_singleton] at this; exact this
  choose! par hpar using hleaf
  obtain ⟨T, hT, hO⟩ := id hD
  have hparL : ∀ l ∈ L, par l ∉ L := fun l hl => (hpar l hl).2.1
  have hnotboth : ∀ u v, D.Adj u v → ¬ D.Adj v u := fun u v h => (hO.2 u v (hO.1 u v h)).mp h
  let D' : Digraph W := ⟨fun u v => D.Adj v u⟩
  let G' : Digraph V := ⟨fun u v => G.Adj v u⟩
  letI : DecidableRel D'.Adj := fun u v => inferInstanceAs (Decidable (D.Adj v u))
  letI : DecidableRel G'.Adj := fun u v => inferInstanceAs (Decidable (G.Adj v u))
  have hD' : IsOrientedTree D' :=
    ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
  have hG' : G'.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u (Ne.symm huv)⟩
  have hpar' : ∀ l ∈ L, (D'.Adj l (par l) ∨ D'.Adj (par l) l) ∧ par l ∉ L ∧
      ∀ z, (D'.Adj l z ∨ D'.Adj z l) → z = par l :=
    fun l hl => ⟨(hpar l hl).1.symm, (hpar l hl).2.1, fun z hz => (hpar l hl).2.2 z hz.symm⟩
  have hb' : ∀ x : V, n ≤ #{u | G'.Adj x u} + 4 ∧ n ≤ #{u | G'.Adj u x} + 4 :=
    fun x => ⟨(hb x).2, (hb x).1⟩
  obtain ⟨l0, hl0⟩ : L.Nonempty := card_pos.mp (by omega)
  have : Nonempty W := ⟨l0⟩
  obtain ⟨w0, -, hw0⟩ := exists_max_image (univ : Finset W) (fun w => #{l ∈ L | D.Adj w l}) univ_nonempty
  obtain ⟨w1, -, hw1⟩ := exists_max_image (univ : Finset W) (fun w => #{l ∈ L | D.Adj l w}) univ_nonempty
  have hpos : 1 ≤ #{l ∈ L | D.Adj w0 l} ∨ 1 ≤ #{l ∈ L | D.Adj l w1} := by
    rcases (hpar l0 hl0).1 with h | h
    · right
      have h1 : 1 ≤ #{l ∈ L | D.Adj l (par l0)} := card_pos.mpr ⟨l0, mem_filter.mpr ⟨hl0, h⟩⟩
      exact h1.trans (hw1 _ (mem_univ _))
    · left
      have h1 : 1 ≤ #{l ∈ L | D.Adj (par l0) l} := card_pos.mpr ⟨l0, mem_filter.mpr ⟨hl0, h⟩⟩
      exact h1.trans (hw0 _ (mem_univ _))
  -- a vertex with a leaf neighbour is not a leaf
  have hnotL_out : ∀ w, 1 ≤ #{l ∈ L | D.Adj w l} → w ∉ L := by
    intro w h
    obtain ⟨l, hl⟩ := card_pos.mp h
    rw [mem_filter] at hl
    have := ((hpar l hl.1).2.2 w (Or.inr hl.2)).symm
    rw [← this]; exact hparL l hl.1
  have hnotL_in : ∀ w, 1 ≤ #{l ∈ L | D.Adj l w} → w ∉ L := by
    intro w h
    obtain ⟨l, hl⟩ := card_pos.mp h
    rw [mem_filter] at hl
    have := ((hpar l hl.1).2.2 w (Or.inl hl.2)).symm
    rw [← this]; exact hparL l hl.1
  have hsplitk : #{l ∈ L | ∃ z, D.Adj z l} + #{l ∈ L | ∃ z, D.Adj l z} = L.card := by
    have e := card_filter_add_card_filter_not (s := L) (fun l => ∃ z, D.Adj z l)
    have : L.filter (fun l => ¬ ∃ z, D.Adj z l) = L.filter (fun l => ∃ z, D.Adj l z) := by
      apply filter_congr; intro l hl
      constructor
      · intro h
        rcases (hpar l hl).1 with h1 | h1
        · exact ⟨_, h1⟩
        · exact absurd ⟨_, h1⟩ h
      · rintro ⟨z, hz⟩ ⟨z', hz'⟩
        have e1 := (hpar l hl).2.2 z (Or.inl hz)
        have e2 := (hpar l hl).2.2 z' (Or.inr hz')
        rw [e1] at hz; rw [e2] at hz'
        exact hnotboth _ _ hz hz'
    rw [this] at e; exact e
  by_cases hJ1k : (#{l ∈ L | D.Adj w0 l} ≤ 1 ∧ #{l ∈ L | D.Adj l w1} ≤ 1) ∧ L.card = 7
  · obtain ⟨⟨ho1, hi1⟩, h7⟩ := hJ1k
    by_cases hk4 : #{l ∈ L | ∃ z, D.Adj z l} = 4 ∨ #{l ∈ L | ∃ z, D.Adj z l} = 0
    · -- reversed orientation, rooted at an in-parent
      obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | ∃ z, D.Adj l z} by omega)
      rw [mem_filter] at hl
      obtain ⟨hlL, z, hz⟩ := hl
      have hz1 : 1 ≤ #{l ∈ L | D.Adj l z} := card_pos.mpr ⟨l, mem_filter.mpr ⟨hlL, hz⟩⟩
      have hzle : #{l ∈ L | D.Adj l z} ≤ 1 := (hw1 z (mem_univ _)).trans hi1
      refine embeds_rev (rh_embed_out hn D' hW hD' G' hV hG' hb' L hk par hpar' z
        (hnotL_in z hz1) hz1 (fun w => ⟨?_, ?_⟩) ?_)
      · change #{l ∈ L | D.Adj l w} ≤ #{l ∈ L | D.Adj l z}
        have := hw1 w (mem_univ _); omega
      · change #{l ∈ L | D.Adj w l} ≤ #{l ∈ L | D.Adj l z}
        have := hw0 w (mem_univ _); omega
      · intro _ _
        change #{l ∈ L | ∃ z, D.Adj l z} ≠ 4
        omega
    · -- original orientation, rooted at an out-parent
      obtain ⟨l, hl⟩ := card_pos.mp (show 0 < #{l ∈ L | ∃ z, D.Adj z l} by omega)
      rw [mem_filter] at hl
      obtain ⟨hlL, z, hz⟩ := hl
      have hz1 : 1 ≤ #{l ∈ L | D.Adj z l} := card_pos.mpr ⟨l, mem_filter.mpr ⟨hlL, hz⟩⟩
      have hzle : #{l ∈ L | D.Adj z l} ≤ 1 := (hw0 z (mem_univ _)).trans ho1
      refine rh_embed_out hn D hW hD G hV hG hb L hk par hpar z (hnotL_out z hz1) hz1
        (fun w => ⟨?_, ?_⟩) ?_
      · have := hw0 w (mem_univ _); omega
      · have := hw1 w (mem_univ _); omega
      · intro _ _; omega
  · by_cases hoi : #{l ∈ L | D.Adj l w1} ≤ #{l ∈ L | D.Adj w0 l}
    · have h1 : 1 ≤ #{l ∈ L | D.Adj w0 l} := by omega
      refine rh_embed_out hn D hW hD G hV hG hb L hk par hpar w0 (hnotL_out w0 h1) h1
        (fun w => ⟨hw0 w (mem_univ _), (hw1 w (mem_univ _)).trans hoi⟩) ?_
      intro hJ h7
      exact absurd ⟨⟨by omega, by omega⟩, h7⟩ hJ1k
    · have h1 : 1 ≤ #{l ∈ L | D.Adj l w1} := by omega
      refine embeds_rev (rh_embed_out hn D' hW hD' G' hV hG' hb' L hk par hpar' w1
        (hnotL_in w1 h1) h1 (fun w => ⟨hw1 w (mem_univ _), ?_⟩) ?_)
      · change #{l ∈ L | D.Adj w l} ≤ #{l ∈ L | D.Adj l w1}
        have := hw0 w (mem_univ _); omega
      · intro hJ h7
        change #{l ∈ L | D.Adj l w1} = 1 at hJ
        exact absurd ⟨⟨by omega, by omega⟩, h7⟩ hJ1k

theorem main : H1 → H2 → OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 n hn ih W _ _ D _ hW hD hk hk3 hint V _ _ G _ hV hG h2S hNR gs hb hend
  classical
  obtain ⟨L0, hL0⟩ : ∃ L0 : Finset W, L0 = ({w | #{z | D.Adj w z ∨ D.Adj z w} = 1} : Finset W) :=
    ⟨_, rfl⟩
  have hmem0 : ∀ w, w ∈ L0 ↔ #{z | D.Adj w z ∨ D.Adj z w} = 1 := by intro w; rw [hL0]; simp
  by_cases h7 : 7 ≤ L0.card
  · refine rh_embed (by omega) D hW hD G hV hG L0 hmem0 h7 (fun x => ⟨(hb x).1, ?_⟩)
    have h1 := out_add_in hG x; have h2 := (hb x).2; rw [hV] at h1; omega
  · rw [hL0] at h7
    by_cases h5 : #{w | #{z | D.Adj w z ∨ D.Adj z w} = 1} = 5
    · exact hH1 n hn ih D hW hD h5 (by omega) G hV hG h2S hNR gs hb hend
    · exact hH2 n hn ih D hW hD (by omega) (by omega) (by omega) G hV hG h2S hNR gs hb hend

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1


namespace OMACombCase1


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
theorem SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_case1Proof :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn _ W _ _ D _ hW hD hL _ V _ _ G _ hV hG _ _ _ hb _
  let L : Finset W := {w | #{z | D.Adj w z ∨ D.Adj z w} = 1}
  refine OMA.SumnerFiveLeaves.embeds_five_leaves hn D hW hD L (fun w => by simp [L]) hL G hV hG
    (fun x => ⟨(hb x).1, ?_⟩)
  have h := OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.out_add_in hG x
  have h' := (hb x).2
  rw [hV] at h
  omega

end OMACombCase1


namespace OMACombCase2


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
theorem SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_case2Proof : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.H2 := by
  intro n _ _ W _ _ D _ hW hD hL hn hn' V _ _ G _ hV hG _ _ _ hb _
  refine six_embed hn hn' D hW hD G hV hG (fun x => ⟨(hb x).1, ?_⟩) hL
  have hsum := OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.out_add_in hG x
  rw [hV] at hsum
  have := (hb x).2
  omega

end OMACombCase2


theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1.H2 :=
  OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_R1.main OMACombCase1.SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_case1Proof OMACombCase2.SumnerUniversalTournamentConjecture_sumner_conjecture_R4_H2_R1_H1_R1_H2_case2Proof
