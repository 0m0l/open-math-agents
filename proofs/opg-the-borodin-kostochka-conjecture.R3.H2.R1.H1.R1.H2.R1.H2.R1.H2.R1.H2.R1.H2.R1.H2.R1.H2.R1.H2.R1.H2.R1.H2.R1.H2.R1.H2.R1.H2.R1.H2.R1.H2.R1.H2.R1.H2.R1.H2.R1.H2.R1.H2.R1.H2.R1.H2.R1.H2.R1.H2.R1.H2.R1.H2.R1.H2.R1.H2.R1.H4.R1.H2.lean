import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace BK

open Finset

section defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

end defs

section basic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp] lemma mem_nb {S : Finset V} {v u : V} : u ∈ nb G S v ↔ u ∈ S ∧ G.Adj v u := by simp [nb]

lemma nb_sub (S : Finset V) (v : V) : nb G S v ⊆ S := filter_subset _ _

lemma nb_mono {S T : Finset V} (h : S ⊆ T) (v : V) : nb G S v ⊆ nb G T v := filter_subset_filter _ h

lemma PC.sub {k : ℕ} {S T : Finset V} {c : V → Fin k} (h : PC G T c) (hs : S ⊆ T) : PC G S c :=
  fun a ha b hb => h a (hs ha) b (hs hb)

lemma Clq.insert {S : Finset V} {v : V} (h : Clq G S) (hv : ∀ u ∈ S, u ≠ v → G.Adj v u) :
    Clq G (insert v S) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with h1 | h1
  · rcases mem_insert.mp hb with h2 | h2
    · exact absurd (h1.trans h2.symm) hab
    · subst h1; exact hv b h2 (Ne.symm hab)
  · rcases mem_insert.mp hb with h2 | h2
    · subst h2; exact (hv a h1 hab).symm
    · exact h a h1 b h2 hab

lemma nb_split (S T : Finset V) (hST : S ⊆ T) (v : V) :
    (nb G T v).card = (nb G S v).card + (nb G (T \ S) v).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_nb, mem_union, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x ∈ S
      · exact Or.inl ⟨hx, h2⟩
      · exact Or.inr ⟨⟨h1, hx⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, -⟩, h2⟩)
      · exact ⟨hST h1, h2⟩
      · exact ⟨h1, h2⟩
  · rw [disjoint_left]
    intro x hx hx'
    rw [mem_nb] at hx hx'
    exact (mem_sdiff.mp hx'.1).2 hx.1

lemma nb_clq {S : Finset V} (h : Clq G S) {v : V} (hv : v ∈ S) : nb G S v = S.erase v := by
  ext x
  rw [mem_nb, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.ne', h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h v hv x h2 (Ne.symm h1)⟩

lemma nb_clq_card {S : Finset V} (h : Clq G S) {v : V} (hv : v ∈ S) :
    (nb G S v).card = S.card - 1 := by rw [nb_clq h hv, card_erase_of_mem hv]

end basic

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma eq_or_of_mem_pair {a b x : V} (h : x ∈ ({a, b} : Finset V)) : x = a ∨ x = b := by
  simpa using h

section single

variable {N C : Finset V} {p q : V}

end single

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma edgeCount_erase (Y : Finset V) (x : V) (hx : x ∈ Y) :
    edgeCount G Y = edgeCount G (Y.erase x) + (nb G Y x).card := by
  let f : V ↪ Sym2 V := ⟨fun v => s(x, v), fun a b h => by
    change s(x, a) = s(x, b) at h
    rcases (Sym2.mk_eq_mk_iff (p := (x, a)) (q := (x, b))).mp h with h | h
    · exact congrArg Prod.snd h
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)⟩
  have he : inducedEdges G Y \ inducedEdges G (Y.erase x) = (nb G Y x).map f := by
    ext e
    constructor
    · intro he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨hY, hn⟩ := mem_sdiff.mp he
        obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp hY
        have h : a = x ∨ b = x := by
          by_contra hn'
          push Not at hn'
          exact hn (mem_inducedEdges.mpr ⟨hab, mem_erase.mpr ⟨hn'.1, ha⟩, mem_erase.mpr ⟨hn'.2, hb⟩⟩)
        rcases h with rfl | rfl
        · exact mem_map.mpr ⟨b, mem_nb.mpr ⟨hb, hab⟩, rfl⟩
        · exact mem_map.mpr ⟨a, mem_nb.mpr ⟨ha, hab.symm⟩, Sym2.eq_swap⟩
    · intro h
      obtain ⟨v, hv, rfl⟩ := mem_map.mp h
      obtain ⟨hvY, hxv⟩ := mem_nb.mp hv
      exact mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hxv, hx, hvY⟩, fun hh =>
        notMem_erase x Y (mem_inducedEdges.mp hh).2.1⟩
  have h := card_sdiff_add_card_eq_card
    (inducedEdges_mono (G := G) (erase_subset x Y))
  rw [he, card_map] at h
  exact h.symm.trans (Nat.add_comm _ _)

lemma Packing.mono_set {Y Z : Finset V} {P : Finset (Finset V)}
    (h : Packing G Y P) (hYZ : Y ⊆ Z) : Packing G Z P :=
  (BK.Packing.mk (h.blocks) (fun Q hQ => (h.inside Q hQ).trans hYZ) (h.disjoint))

lemma Packing.covered_subset {Y : Finset V} {P : Finset (Finset V)} (h : Packing G Y P) :
    covered P ⊆ Y := by
  intro x hx
  obtain ⟨Q, hQ, hxQ⟩ := mem_covered.mp hx
  exact h.inside Q hQ hxQ

lemma edgeCount_le_alpha (Y : Finset V) : edgeCount G Y ≤ alpha G Y := by
  have he : Packing G Y ∅ := (BK.Packing.mk (by simp) (by simp) (by simp))
  simpa [packValue, unpacked, covered] using packValue_le_alpha he

private lemma edgeCount_add_le {S T Y : Finset V} (hS : S ⊆ Y) (hT : T ⊆ Y)
    (hST : Disjoint S T) : edgeCount G S + edgeCount G T ≤ edgeCount G Y := by
  have hj : Disjoint (inducedEdges G S) (inducedEdges G T) := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact Finset.disjoint_left.mp hST (mem_inducedEdges.mp he).2.1 (mem_inducedEdges.mp he').2.1
  unfold edgeCount
  rw [← card_union_of_disjoint hj]
  exact card_le_card (union_subset (inducedEdges_mono hS) (inducedEdges_mono hT))

/-- The upper marginal bounds in Lemma 3.1, for any maximizing packing. -/
lemma marginal_le_of_maximizing {Y : Finset V} {P : Finset (Finset V)} {x : V}
    (hP : Packing G Y P) (hmax : packValue G Y P = alpha G Y) (hx : x ∈ Y) :
    (x ∈ covered P → marginal G Y x ≤ 4) ∧
    (x ∉ covered P → marginal G Y x ≤ (nb G (unpacked Y P) x).card) := by
  constructor
  · intro hxP
    obtain ⟨Q, hQ, hxQ⟩ := mem_covered.mp hxP
    let D := P.erase Q
    have hdx : ∀ B ∈ D, x ∉ B := by
      intro B hB hxB
      obtain ⟨hBQ, hBP⟩ := mem_erase.mp hB
      exact Finset.disjoint_left.mp (hP.disjoint B hBP Q hQ hBQ) hxB hxQ
    have hpack : Packing G (Y.erase x) D :=
      (BK.Packing.mk ((hP.sub (erase_subset _ _)).blocks) (fun B hB v hv =>
        mem_erase.mpr ⟨fun e => hdx B hB (e ▸ hv), hP.inside B (mem_of_mem_erase hB) hv⟩) (
        (hP.sub (erase_subset _ _)).disjoint))
    have h1 : unpacked Y P ⊆ unpacked (Y.erase x) D := by
      intro v hv
      obtain ⟨hvY, hvP⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hvP (e ▸ hxP), hvY⟩,
        fun h => hvP (covered_mono (erase_subset _ _) h)⟩
    have h2 : Q.erase x ⊆ unpacked (Y.erase x) D := by
      intro v hv
      obtain ⟨hvx, hvQ⟩ := mem_erase.mp hv
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx, hP.inside Q hQ hvQ⟩, ?_⟩
      intro hvD
      obtain ⟨B, hB, hvB⟩ := mem_covered.mp hvD
      obtain ⟨hBQ, hBP⟩ := mem_erase.mp hB
      exact Finset.disjoint_left.mp (hP.disjoint B hBP Q hQ hBQ) hvB hvQ
    have hdis : Disjoint (unpacked Y P) (Q.erase x) := Finset.disjoint_left.mpr fun _ hv hv' =>
      (mem_sdiff.mp hv).2 (mem_covered.mpr ⟨Q, hQ, mem_of_mem_erase hv'⟩)
    have h3 := edgeCount_add_le (G := G) h1 h2 hdis
    have h4 : edgeCount G (Q.erase x) = 3 := by
      rw [edgeCount_clique ((hP.blocks Q hQ).1.sub (erase_subset _ _)),
        card_erase_of_mem hxQ, (hP.blocks Q hQ).2]
      decide
    have h5 := packValue_le_alpha hpack
    have h6 : D.card + 1 = P.card := by
      dsimp [D]
      rw [card_erase_of_mem hQ]
      have := card_pos.mpr ⟨Q, hQ⟩
      omega
    unfold packValue at hmax h5
    unfold marginal
    omega
  · intro hn
    have hpack : Packing G (Y.erase x) P :=
      (BK.Packing.mk (hP.blocks) (fun Q hQ v hv => mem_erase.mpr
        ⟨fun e => hn (mem_covered.mpr ⟨Q, hQ, e ▸ hv⟩), hP.inside Q hQ hv⟩) (hP.disjoint))
    have he : unpacked (Y.erase x) P = (unpacked Y P).erase x := by
      ext v
      simp only [unpacked, mem_sdiff, mem_erase]
      tauto
    have hsplit := edgeCount_erase (G := G) (unpacked Y P) x (mem_sdiff.mpr ⟨hx, hn⟩)
    have hle := packValue_le_alpha hpack
    unfold packValue at hmax hle
    rw [he] at hle
    unfold marginal
    omega

lemma marginal_le_max_degree {Y : Finset V} {x : V} (hx : x ∈ Y) :
    marginal G Y x ≤ max 4 ((nb G Y x).card : ℤ) := by
  obtain ⟨P, hP, he⟩ := exists_maximizingPacking (G := G) Y
  have h := marginal_le_of_maximizing hP he hx
  by_cases hxP : x ∈ covered P
  · exact (h.1 hxP).trans (le_max_left _ _)
  · have hs := card_le_card (nb_mono (G := G) (show unpacked Y P ⊆ Y from sdiff_subset) x)
    exact (h.2 hxP).trans ((by exact_mod_cast hs : ((nb G (unpacked Y P) x).card : ℤ) ≤
      (nb G Y x).card).trans (le_max_right _ _))

private lemma inducedEdges_disjoint {A B : Finset V} (h : Disjoint A B) :
    Disjoint (inducedEdges G A) (inducedEdges G B) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.inductionOn with
  | _ a b => exact Finset.disjoint_left.mp h (mem_inducedEdges.mp he).2.1 (mem_inducedEdges.mp hf).2.1

private lemma sdiff_unpacked (Y : Finset V) (P S : Finset (Finset V)) :
    unpacked Y (P ∪ S) = unpacked Y P \ covered S := by
  ext v
  simp only [unpacked, mem_sdiff, mem_covered, mem_union]
  constructor
  · rintro ⟨hv, hn⟩
    exact ⟨⟨hv, fun ⟨Q, hQ, h⟩ => hn ⟨Q, Or.inl hQ, h⟩⟩,
      fun ⟨Q, hQ, h⟩ => hn ⟨Q, Or.inr hQ, h⟩⟩
  · rintro ⟨⟨hv, hp⟩, hs⟩
    exact ⟨hv, fun ⟨Q, hQ, h⟩ => hQ.elim (fun hQ => hp ⟨Q, hQ, h⟩) (fun hQ => hs ⟨Q, hQ, h⟩)⟩

private lemma unpacked_without {Y : Finset V} {P S : Finset (Finset V)} (hS : S ⊆ P) :
    unpacked Y P = unpacked Y (P \ S) \ covered S := by
  have he : P \ S ∪ S = P := by
    apply Subset.antisymm (union_subset sdiff_subset hS)
    intro B hB
    by_cases hb : B ∈ S
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hB, hb⟩)
  rw [← sdiff_unpacked, he]

private lemma card_internal (P : Finset (Finset V)) {Y : Finset V} (hp : Packing G Y P) :
    (P.biUnion (inducedEdges G)).card = 6 * P.card := by
  have hd : (P : Set (Finset V)).PairwiseDisjoint (inducedEdges G) := by
    intro A hA B hB hAB
    exact inducedEdges_disjoint (hp.disjoint A hA B hB hAB)
  rw [card_biUnion hd, sum_const_nat (m := 6) (fun B hB => ?_), Nat.mul_comm]
  unfold inducedEdges
  change edgeCount G B = 6
  rw [edgeCount_clique (hp.blocks B hB).1, (hp.blocks B hB).2]
  decide

private lemma edge_subtract_mono {A B : Finset V} (h : A ⊆ B) (C : Finset V) :
    inducedEdges G A \ inducedEdges G (A \ C) ⊆ inducedEdges G B \ inducedEdges G (B \ C) := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp he
    refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hab, h ha, h hb⟩, fun h' => ?_⟩
    obtain ⟨_, ha', hb'⟩ := mem_inducedEdges.mp h'
    exact hn (mem_inducedEdges.mpr ⟨hab, mem_sdiff.mpr ⟨ha, (mem_sdiff.mp ha').2⟩,
      mem_sdiff.mpr ⟨hb, (mem_sdiff.mp hb').2⟩⟩)

private lemma unpacked_anti {Y : Finset V} {P Q : Finset (Finset V)} (h : P ⊆ Q) :
    unpacked Y Q ⊆ unpacked Y P := fun _ hx =>
  mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hh => (mem_sdiff.mp hx).2 (covered_mono h hh)⟩

private lemma Feasible.drop_loss {Y : Finset V} {P S : Finset (Finset V)}
    (hP : Feasible G Y P) (hs : S ⊆ P) :
    (inducedEdges G (unpacked Y (P \ S)) \ inducedEdges G (unpacked Y P)).card ≤ 7 * S.card := by
  have h1 := hP.2 (P \ S) sdiff_subset
  have h2 := card_sdiff_add_card_eq_card (inducedEdges_mono (G := G)
    (unpacked_anti (Y := Y) (show P \ S ⊆ P from sdiff_subset)))
  change (inducedEdges G (unpacked Y (P \ S)) \ inducedEdges G (unpacked Y P)).card +
    (inducedEdges G (unpacked Y P)).card = (inducedEdges G (unpacked Y (P \ S))).card at h2
  have h3 := card_sdiff_add_card_eq_card hs
  unfold packValue edgeCount at h1
  omega

private lemma Packing.union_of_compatible {Y : Finset V} {P Q : Finset (Finset V)}
    (hP : Packing G Y P) (hQ : Packing G Y Q)
    (h : ∀ A ∈ P, ∀ B ∈ Q, A ≠ B → Disjoint A B) : Packing G Y (P ∪ Q) := by
  refine Packing.mk (fun A hA => (mem_union.mp hA).elim (hP.blocks A) (hQ.blocks A))
    (fun A hA => (mem_union.mp hA).elim (hP.inside A) (hQ.inside A)) ?_
  intro A hA B hB hAB
  rcases mem_union.mp hA with ha | ha <;> rcases mem_union.mp hB with hb | hb
  · exact hP.disjoint A ha B hb hAB
  · exact h A ha B hb hAB
  · exact (h B hb A ha hAB.symm).symm
  · exact hQ.disjoint A ha B hb hAB

lemma red_packing (Y : Finset V) : Packing G Y (red G Y) :=
  (Classical.choose_spec (exists_greatestPacking (G := G) Y)).1

lemma red_maximizes (Y : Finset V) : packValue G Y (red G Y) = alpha G Y :=
  (Classical.choose_spec (exists_greatestPacking (G := G) Y)).2.1

lemma Feasible.subset_red {Y : Finset V} {P : Finset (Finset V)} (hP : Feasible G Y P) :
    P ⊆ red G Y := (Classical.choose_spec (exists_greatestPacking (G := G) Y)).2.2 P hP

lemma red_isolated {Y B Q : Finset V} (hB : B ∈ red G Y) (hQ : Pack G Q) (hQY : Q ⊆ Y)
    (hne : Q ≠ B) : Disjoint B Q :=
  (feasible_of_maximizing (red_packing Y) (red_maximizes Y)).pack_isolated hB hQ hQY hne

lemma Packing.disjoint_from_red {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G (ordinary G Y) P) : Disjoint (red G Y) P := by
  apply Finset.disjoint_left.mpr
  intro A ha haP
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by rw [(hP.blocks A haP).2]; decide)
  exact (mem_sdiff.mp (hP.inside A haP hx)).2 (mem_covered.mpr ⟨A, ha, hx⟩)

private lemma Packing.union_ordinary {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G (ordinary G Y) P) : Packing G Y (red G Y ∪ P) := by
  apply (red_packing Y).union_of_compatible (hP.mono_set sdiff_subset)
  intro A ha B hb _
  exact Finset.disjoint_left.mpr fun x hxA hxB =>
    (mem_sdiff.mp (hP.inside B hb hxB)).2 (mem_covered.mpr ⟨A, ha, hxA⟩)

private lemma value_union_ordinary {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G (ordinary G Y) P) :
    packValue G Y (red G Y ∪ P) = packValue G (ordinary G Y) P + 7 * (red G Y).card := by
  unfold packValue
  rw [sdiff_unpacked, card_union_of_disjoint hP.disjoint_from_red, Nat.mul_add]
  change edgeCount G (unpacked (ordinary G Y) P) + _ = _
  omega

/-- The empty packing is the unique maximizing packing on the ordinary graph. -/
lemma ordinary_strict {Y : Finset V} {P : Finset (Finset V)} (hP : Packing G (ordinary G Y) P)
    (hne : P.Nonempty) : packValue G (ordinary G Y) P < edgeCount G (ordinary G Y) := by
  have hval := packValue_le_alpha hP.union_ordinary
  rw [value_union_ordinary hP, ← red_maximizes] at hval
  change _ ≤ edgeCount G (ordinary G Y) + 7 * (red G Y).card at hval
  by_contra hn
  have h : packValue G Y (red G Y ∪ P) = alpha G Y := by
    rw [value_union_ordinary hP, ← red_maximizes]
    change _ = edgeCount G (ordinary G Y) + 7 * (red G Y).card
    omega
  have hs := (feasible_of_maximizing hP.union_ordinary h).subset_red
  obtain ⟨B, hb⟩ := hne
  exact Finset.disjoint_left.mp hP.disjoint_from_red (hs (mem_union_right _ hb)) hb

lemma alpha_ordinary (Y : Finset V) : alpha G (ordinary G Y) = edgeCount G (ordinary G Y) := by
  obtain ⟨P, hP, he⟩ := exists_maximizingPacking (G := G) (ordinary G Y)
  rcases P.eq_empty_or_nonempty with rfl | hne
  · simpa [packValue, unpacked, covered] using he.symm
  · exact False.elim ((not_lt_of_ge (edgeCount_le_alpha _)) (he ▸ ordinary_strict hP hne))

/-- Edges between distinct packs or from a packed to an unpacked vertex. -/
def packingCrossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V)
    (P : Finset (Finset V)) : Finset (Sym2 V) :=
  inducedEdges G Y \ (inducedEdges G (unpacked Y P) ∪ P.biUnion (inducedEdges G))

lemma packing_value_balance {Y : Finset V} {P : Finset (Finset V)} (hP : Packing G Y P) :
    packValue G Y P + (packingCrossEdges G Y P).card = edgeCount G Y + P.card := by
  have hu : inducedEdges G (unpacked Y P) ∪ P.biUnion (inducedEdges G) ⊆ inducedEdges G Y := by
    apply union_subset (inducedEdges_mono sdiff_subset)
    intro e he
    obtain ⟨B, hb, he⟩ := mem_biUnion.mp he
    exact inducedEdges_mono (hP.inside B hb) he
  have hd : Disjoint (inducedEdges G (unpacked Y P)) (P.biUnion (inducedEdges G)) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨B, hb, hf⟩ := mem_biUnion.mp hf
    have hh : Disjoint (unpacked Y P) B := Finset.disjoint_left.mpr fun _ hx hxb =>
      (mem_sdiff.mp hx).2 (mem_covered.mpr ⟨B, hb, hxb⟩)
    exact Finset.disjoint_left.mp (inducedEdges_disjoint (G := G) hh) he hf
  have hs := card_sdiff_add_card_eq_card hu
  rw [card_union_of_disjoint hd, card_internal P hP] at hs
  change (packingCrossEdges G Y P).card + (edgeCount G (unpacked Y P) + 6 * P.card) =
    edgeCount G Y at hs
  unfold packValue
  omega

/-- The strict edge inequality (2) of Lemma 3.1. -/
lemma ordinary_cross_gt {Y : Finset V} {P : Finset (Finset V)} (hP : Packing G (ordinary G Y) P)
    (hne : P.Nonempty) : P.card < (packingCrossEdges G (ordinary G Y) P).card := by
  have h := packing_value_balance hP
  have h' := ordinary_strict hP hne
  omega

private lemma Feasible.restrict {Y Z : Finset V} {P : Finset (Finset V)} (hP : Feasible G Y P)
    (hZY : Z ⊆ Y) (hZ : Packing G Z P) : Feasible G Z P := by
  refine ⟨hZ, fun T hTP => ?_⟩
  let S := P \ T
  have hs : S ⊆ P := sdiff_subset
  have he : P \ S = T := by
    ext A
    simp only [S, mem_sdiff]
    exact ⟨fun h => by tauto, fun h => ⟨hTP h, fun hh => hh.2 h⟩⟩
  have hm : unpacked Z T ⊆ unpacked Y T := fun _ hv =>
    mem_sdiff.mpr ⟨hZY (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
  have hl := card_le_card (edge_subtract_mono (G := G) hm (covered S))
  have h1 := unpacked_without (Y := Y) hs
  have h2 := unpacked_without (Y := Z) hs
  rw [he] at h1 h2
  rw [← h1, ← h2] at hl
  have hb := hP.drop_loss hs
  rw [he] at hb
  have hc := card_sdiff_add_card_eq_card (inducedEdges_mono (G := G) (unpacked_anti (Y := Z) hTP))
  have ht := card_sdiff_add_card_eq_card hTP
  change S.card + T.card = P.card at ht
  change (inducedEdges G (unpacked Z T) \ inducedEdges G (unpacked Z P)).card +
    (inducedEdges G (unpacked Z P)).card = (inducedEdges G (unpacked Z T)).card at hc
  unfold packValue edgeCount
  omega

lemma Packing.residual {Y : Finset V} {P Q : Finset (Finset V)} (hP : Packing G Y P)
    (hQ : Q ⊆ P) : Packing G (unpacked Y Q) (P \ Q) := by
  refine (BK.Packing.mk ((hP.sub sdiff_subset).blocks) (?_) ((hP.sub sdiff_subset).disjoint))
  intro B hB x hx
  obtain ⟨hBP, hBQ⟩ := mem_sdiff.mp hB
  refine mem_sdiff.mpr ⟨hP.inside B hBP hx, fun hh => ?_⟩
  obtain ⟨A, ha, hxA⟩ := mem_covered.mp hh
  exact Finset.disjoint_left.mp (hP.disjoint B hBP A (hQ ha) (fun e => hBQ (e.symm ▸ ha))) hx hxA

lemma Packing.union_residual {Y : Finset V} {P Q : Finset (Finset V)}
    (hQ : Packing G Y Q) (hP : Packing G (unpacked Y Q) P) :
    Packing G Y (Q ∪ P) ∧
      packValue G Y (Q ∪ P) = packValue G (unpacked Y Q) P + 7 * Q.card := by
  have hx : ∀ A ∈ Q, ∀ B ∈ P, Disjoint A B := by
    intro A ha B hb
    exact Finset.disjoint_left.mpr fun x hxA hxB =>
      (mem_sdiff.mp (hP.inside B hb hxB)).2 (mem_covered.mpr ⟨A, ha, hxA⟩)
  have hd : Disjoint Q P := by
    apply Finset.disjoint_left.mpr
    intro B hBQ hBP
    obtain ⟨x, hxB⟩ := card_pos.mp (show 0 < B.card by rw [(hQ.blocks B hBQ).2]; decide)
    exact Finset.disjoint_left.mp (hx B hBQ B hBP) hxB hxB
  refine ⟨hQ.union_of_compatible (hP.mono_set sdiff_subset) (fun A ha B hb _ => hx A ha B hb), ?_⟩
  unfold packValue
  rw [sdiff_unpacked, card_union_of_disjoint hd, Nat.mul_add]
  change edgeCount G (unpacked (unpacked Y Q) P) + _ = _
  omega

private lemma Feasible.red_residual {Y : Finset V} {Q : Finset (Finset V)} (hQ : Feasible G Y Q) :
    red G Y = Q ∪ red G (unpacked Y Q) ∧
    alpha G Y = alpha G (unpacked Y Q) + 7 * Q.card := by
  have hsub := hQ.subset_red
  let D := red G Y \ Q
  have hD := (red_packing Y).residual hsub
  have he : Q ∪ D = red G Y := by
    apply Subset.antisymm (union_subset hsub sdiff_subset)
    intro A hA
    by_cases hh : A ∈ Q
    · exact mem_union_left _ hh
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hA, hh⟩)
  have h1 := (hQ.1.union_residual hD).2
  rw [he, red_maximizes] at h1
  have h2 := hQ.1.union_residual (red_packing (G := G) (unpacked Y Q))
  rw [red_maximizes] at h2
  have hle := packValue_le_alpha h2.1
  rw [h2.2, h1] at hle
  change alpha G (unpacked Y Q) + 7 * Q.card ≤ packValue G (unpacked Y Q) D + 7 * Q.card at hle
  have heD : packValue G (unpacked Y Q) D = alpha G (unpacked Y Q) :=
    le_antisymm (packValue_le_alpha hD) (by omega)
  have heA : alpha G Y = alpha G (unpacked Y Q) + 7 * Q.card := by
    rw [h1, heD]
  have hh := (feasible_of_maximizing h2.1 (h2.2.trans heA.symm)).subset_red
  have hh' := (feasible_of_maximizing hD heD).subset_red
  exact ⟨Subset.antisymm (he ▸ union_subset_union Subset.rfl hh') hh, heA⟩

lemma red_sdiff_ordinary {Y Z : Finset V} (hZ : Z ⊆ ordinary G Y) :
    red G (Y \ Z) = red G Y ∪ red G (ordinary G Y \ Z) ∧
    alpha G (Y \ Z) = alpha G (ordinary G Y \ Z) + 7 * (red G Y).card := by
  have hR := red_packing (G := G) Y
  have hRs : Packing G (Y \ Z) (red G Y) :=
    (BK.Packing.mk (hR.blocks) (fun B hB v hv => mem_sdiff.mpr ⟨hR.inside B hB hv,
        fun hz => (mem_sdiff.mp (hZ hz)).2 (mem_covered.mpr ⟨B, hB, hv⟩)⟩) (hR.disjoint))
  have h := (feasible_of_maximizing hR (red_maximizes Y)).restrict sdiff_subset hRs
  have he : unpacked (Y \ Z) (red G Y) = ordinary G Y \ Z := by
    ext v
    simp only [ordinary, unpacked, mem_sdiff]
    tauto
  simpa only [he] using h.red_residual

lemma marginal_ordinary_excess {Y : Finset V} {x : V} (hx : x ∈ ordinary G Y) :
    marginal G Y x = ((nb G (ordinary G Y) x).card : ℤ) -
      ((alpha G ((ordinary G Y).erase x) : ℤ) - edgeCount G ((ordinary G Y).erase x)) := by
  have h := (red_sdiff_ordinary (G := G) (singleton_subset_iff.mpr hx)).2
  rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at h
  have hw := alpha_ordinary (G := G) Y
  have he := red_maximizes (G := G) Y
  change edgeCount G (ordinary G Y) + 7 * (red G Y).card = alpha G Y at he
  have hcount := edgeCount_erase (G := G) (ordinary G Y) x hx
  unfold marginal
  omega

namespace State

private lemma not_open_neighbors {s : State G} {v : V} (hn : ¬ s.OpenLeft v) :
    ∃ S ⊆ nb G s.left v, Pack G S := by
  unfold OpenLeft FiveFree at hn
  push Not at hn
  obtain ⟨K, hK, hf⟩ := hn
  have hvK : v ∈ K := by
    by_contra hvK
    apply s.freeLeft K _ hf
    intro x hx
    exact (mem_insert.mp (hK hx)).resolve_left (fun e => hvK (e ▸ hx))
  refine ⟨K.erase v, ?_, hf.1.sub (erase_subset _ _), ?_⟩
  · intro x hx
    obtain ⟨hne, hxK⟩ := mem_erase.mp hx
    exact mem_nb.mpr ⟨(mem_insert.mp (hK hxK)).resolve_left hne, hf.1 v hvK x hxK hne.symm⟩
  · rw [card_erase_of_mem hvK, hf.2]

private lemma fill_marginal_ge {s : State G} (hs : s.Primary)
    {v : V} (hv : v ∈ s.vacancies) (ho : s.OpenLeft v) :
    5 ≤ marginal G (insert v s.left) v := by
  have hn : v ∉ s.left := fun h => Finset.disjoint_left.mp s.sepLeft h hv
  have h := hs (s.fillLeft hv ho)
  change s.value ≤ alpha G (insert v s.left) + alpha G s.right + 5 * (s.vacancies.erase v).card at h
  unfold value at h
  rw [card_erase_of_mem hv] at h
  unfold marginal
  rw [erase_insert hn]
  have := card_pos.mpr ⟨v, hv⟩
  omega

private lemma open_contacts_ge {s : State G} (hs : s.Primary)
    {v : V} (hv : v ∈ s.vacancies) (ho : s.OpenLeft v) :
    5 ≤ (nb G s.left v).card := by
  have hu := marginal_le_max_degree (G := G) (mem_insert_self v s.left)
  have he : nb G (insert v s.left) v = nb G s.left v := by
    ext x
    simp only [mem_nb, mem_insert]
    exact ⟨fun ⟨h, ha⟩ => ⟨h.resolve_left ha.ne.symm, ha⟩, fun ⟨h, ha⟩ => ⟨Or.inr h, ha⟩⟩
  rw [he] at hu
  have hl := fill_marginal_ge hs hv ho
  omega

lemma vacancy_contacts_left {s : State G} (hs : s.Primary) {v : V} (hv : v ∈ s.vacancies) :
    4 ≤ (nb G s.left v).card ∧ ((nb G s.left v).card = 4 → Clq G (nb G s.left v)) := by
  by_cases ho : s.OpenLeft v
  · have h := open_contacts_ge hs hv ho
    exact ⟨by omega, fun he => False.elim (by omega)⟩
  · obtain ⟨Q, hQ, hp⟩ := not_open_neighbors ho
    have hle := card_le_card hQ
    rw [hp.2] at hle
    refine ⟨hle, fun he => ?_⟩
    have e := eq_of_subset_of_card_le hQ (show (nb G s.left v).card ≤ Q.card by rw [he, hp.2])
    exact e ▸ hp.1

lemma vacancy_contacts_right {s : State G} (hs : s.Primary) {v : V} (hv : v ∈ s.vacancies) :
    4 ≤ (nb G s.right v).card ∧ ((nb G s.right v).card = 4 → Clq G (nb G s.right v)) :=
  vacancy_contacts_left (primary_swap hs) hv

private lemma contacts_bound {s : State G} (hG : Host G) (v : V) :
    (nb G s.left v).card + (nb G s.right v).card ≤ 9 := by
  have hj : Disjoint (nb G s.left v) (nb G s.right v) :=
    s.sepSides.mono (nb_sub _ _) (nb_sub _ _)
  have hc := card_le_card (union_subset (nb_mono (G := G) (subset_univ s.left) v)
    (nb_mono (G := G) (subset_univ s.right) v))
  rw [card_union_of_disjoint hj] at hc
  exact hc.trans (hG.deg v)

/-- Lemma 3.3(1), for a vacancy open on the left. Swapping sides gives the other version. -/
lemma open_fill {s : State G} (hG : Host G) (hs : s.Primary)
    {v : V} (hv : v ∈ s.vacancies) (ho : s.OpenLeft v) :
    (nb G s.left v).card = 5 ∧ (nb G s.right v).card = 4 ∧ (s.fillLeft hv ho).Primary := by
  have h1 := open_contacts_ge hs hv ho
  have h2 := (vacancy_contacts_right hs hv).1
  have h3 := contacts_bound hG v (s := s)
  have h5 : (nb G s.left v).card = 5 := by omega
  refine ⟨h5, by omega, ?_⟩
  have hmax := marginal_le_max_degree (G := G) (mem_insert_self v s.left)
  have he : nb G (insert v s.left) v = nb G s.left v := by
    ext x
    simp only [mem_nb, mem_insert]
    exact ⟨fun ⟨h, ha⟩ => ⟨h.resolve_left ha.ne.symm, ha⟩, fun ⟨h, ha⟩ => ⟨Or.inr h, ha⟩⟩
  have hn : v ∉ s.left := fun h => Finset.disjoint_left.mp s.sepLeft h hv
  rw [he, h5] at hmax
  unfold marginal at hmax
  rw [erase_insert hn] at hmax
  intro t
  apply le_trans _ (hs t)
  change alpha G (insert v s.left) + alpha G s.right + 5 * (s.vacancies.erase v).card ≤ s.value
  unfold value
  rw [card_erase_of_mem hv]
  have := card_pos.mpr ⟨v, hv⟩
  omega

/-- The upper marginal bound in Lemma 3.3(2). -/
lemma side_marginal_le {s : State G} (hs : s.Primary) {x : V} (hx : x ∈ s.left) :
    marginal G s.left x ≤ 5 := by
  have h := hs (s.vacateLeft hx)
  change s.value ≤ alpha G (s.left.erase x) + alpha G s.right + 5 * (insert x s.vacancies).card at h
  unfold value at h
  rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp s.sepLeft hx h)] at h
  unfold marginal
  dsimp only [State.vacancies] at *
  omega

lemma primary_vacate {s : State G} (hs : s.Primary) {x : V} (hx : x ∈ s.left)
    (hr : s.ReleasableLeft x) : (s.vacateLeft hx).Primary := by
  intro t
  apply le_trans _ (hs t)
  change alpha G (s.left.erase x) + alpha G s.right + 5 * (insert x s.vacancies).card ≤ s.value
  unfold value
  rw [card_insert_of_notMem (fun h => Finset.disjoint_left.mp s.sepLeft hx h)]
  unfold ReleasableLeft marginal at hr
  dsimp only [State.vacancies] at *
  omega

/-- Lemma 3.3(2), including the support clique of a releasable vertex. -/
lemma releasable_support {s : State G} (hG : Host G) (hs : s.Primary) {x : V}
    (hx : x ∈ s.left) (hr : s.ReleasableLeft x) :
    x ∈ ordinary G s.left ∧ nb G s.left x = nb G (ordinary G s.left) x ∧
    (nb G s.left x).card = 5 ∧ Pack G (nb G s.right x) ∧
    nb G univ x = nb G s.left x ∪ nb G s.right x := by
  have hm := marginal_le_of_maximizing (red_packing (G := G) s.left) (red_maximizes s.left) hx
  have hr' : marginal G s.left x = 5 := hr
  have hnot : x ∉ covered (red G s.left) := fun h => by have := hm.1 h; omega
  have hxO : x ∈ ordinary G s.left := mem_sdiff.mpr ⟨hx, hnot⟩
  have hl := hm.2 hnot
  change marginal G s.left x ≤ ((nb G (ordinary G s.left) x).card : ℤ) at hl
  have hsub := nb_mono (G := G) (show ordinary G s.left ⊆ s.left from sdiff_subset) x
  have hc := card_le_card hsub
  have hv := primary_vacate hs hx hr
  have hright := vacancy_contacts_right hv (mem_insert_self x s.vacancies)
  change 4 ≤ (nb G s.right x).card ∧ _ at hright
  have hbound := contacts_bound hG x (s := s)
  have hleft5 : (nb G s.left x).card = 5 := by omega
  have hright4 : (nb G s.right x).card = 4 := by omega
  refine ⟨hxO, (eq_of_subset_of_card_le hsub (by omega)).symm, hleft5,
    ⟨hright.2 hright4, hright4⟩, ?_⟩
  apply (eq_of_subset_of_card_le (union_subset (nb_mono (subset_univ _) _) (nb_mono (subset_univ _) _)) ?_).symm
  have hd : Disjoint (nb G s.left x) (nb G s.right x) :=
    s.sepSides.mono (nb_sub _ _) (nb_sub _ _)
  rw [card_union_of_disjoint hd, hleft5, hright4]
  exact hG.deg x

end State

lemma Anticomplete.symm {A B : Finset V} (h : Anticomplete G A B) : Anticomplete G B A :=
  fun _ ha _ hb e => h _ hb _ ha e.symm

lemma Anticomplete.mono {A B C D : Finset V} (h : Anticomplete G A B)
    (hc : C ⊆ A) (hd : D ⊆ B) : Anticomplete G C D :=
  fun _ hx _ hy => h _ (hc hx) _ (hd hy)

lemma edgeCount_union_of_anticomplete {A B : Finset V} (hd : Disjoint A B)
    (h : Anticomplete G A B) : edgeCount G (A ∪ B) = edgeCount G A + edgeCount G B := by
  have he : inducedEdges G (A ∪ B) = inducedEdges G A ∪ inducedEdges G B := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [mem_inducedEdges, mem_union]
      exact ⟨fun ⟨hab, ha, hb⟩ => by
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact Or.inl ⟨hab, ha, hb⟩
        · exact False.elim (h a ha b hb hab)
        · exact False.elim (h b hb a ha hab.symm)
        · exact Or.inr ⟨hab, ha, hb⟩,
        fun hh => hh.elim (fun ⟨hab, ha, hb⟩ => ⟨hab, Or.inl ha, Or.inl hb⟩)
          (fun ⟨hab, ha, hb⟩ => ⟨hab, Or.inr ha, Or.inr hb⟩)⟩
  unfold edgeCount
  rw [he, card_union_of_disjoint (inducedEdges_disjoint hd)]

private lemma clq_split {A B Q : Finset V} (hd : Disjoint A B) (ha : Anticomplete G A B)
    (hq : Q ⊆ A ∪ B) (hQ : Clq G Q) : Q ⊆ A ∨ Q ⊆ B := by
  by_cases hk : Q ⊆ A
  · exact Or.inl hk
  · obtain ⟨b, hbQ, hn⟩ := not_subset.mp hk
    have hbB := (mem_union.mp (hq hbQ)).resolve_left hn
    refine Or.inr (fun a haQ => (mem_union.mp (hq haQ)).resolve_left fun haA => ?_)
    exact ha a haA b hbB (hQ a haQ b hbQ (fun e => Finset.disjoint_left.mp hd haA (e.symm ▸ hbB)))

private lemma packValue_union_sep {A B : Finset V} {P Q : Finset (Finset V)}
    (hd : Disjoint A B) (ha : Anticomplete G A B) (hP : Packing G A P) (hQ : Packing G B Q) :
    Packing G (A ∪ B) (P ∪ Q) ∧ packValue G (A ∪ B) (P ∪ Q) = packValue G A P + packValue G B Q := by
  have hcompat : ∀ C ∈ P, ∀ D ∈ Q, Disjoint C D :=
    fun C hc D hD => hd.mono (hP.inside C hc) (hQ.inside D hD)
  have hpq : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro C hC hC'
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by rw [(hP.blocks C hC).2]; decide)
    exact Finset.disjoint_left.mp (hcompat C hC C hC') hx hx
  have hcovP := hP.covered_subset
  have hcovQ := hQ.covered_subset
  have he : unpacked (A ∪ B) (P ∪ Q) = unpacked A P ∪ unpacked B Q := by
    ext v
    simp only [mem_union, unpacked, mem_sdiff]
    have hcv : v ∈ covered (P ∪ Q) ↔ v ∈ covered P ∨ v ∈ covered Q := by
      simp only [mem_covered, mem_union]
      constructor
      · rintro ⟨C, hC | hC, hv⟩
        · exact Or.inl ⟨C, hC, hv⟩
        · exact Or.inr ⟨C, hC, hv⟩
      · rintro (⟨C, hC, hv⟩ | ⟨C, hC, hv⟩)
        · exact ⟨C, Or.inl hC, hv⟩
        · exact ⟨C, Or.inr hC, hv⟩
    rw [hcv]
    have h1 : v ∈ A → v ∉ covered Q := fun h hh => Finset.disjoint_left.mp hd h (hcovQ hh)
    have h2 : v ∈ B → v ∉ covered P := fun h hh => Finset.disjoint_left.mp hd (hcovP hh) h
    tauto
  refine ⟨(hP.mono_set subset_union_left).union_of_compatible
    (hQ.mono_set subset_union_right) (fun C hC D hD _ => hcompat C hC D hD), ?_⟩
  unfold packValue
  rw [he, edgeCount_union_of_anticomplete (hd.mono (show unpacked A P ⊆ A from sdiff_subset) (show unpacked B Q ⊆ B from sdiff_subset))
    (ha.mono sdiff_subset sdiff_subset), card_union_of_disjoint hpq, Nat.mul_add]
  omega

lemma alpha_union_of_anticomplete {A B : Finset V} (hd : Disjoint A B)
    (ha : Anticomplete G A B) : alpha G (A ∪ B) = alpha G A + alpha G B := by
  obtain ⟨P, hp, he⟩ := exists_maximizingPacking (G := G) A
  obtain ⟨Q, hq, hf⟩ := exists_maximizingPacking (G := G) B
  have h := packValue_union_sep hd ha hp hq
  have hl := packValue_le_alpha h.1
  rw [h.2, he, hf] at hl
  apply le_antisymm _ hl
  obtain ⟨R, hr, hg⟩ := exists_maximizingPacking (G := G) (A ∪ B)
  let U := R.filter fun C => C ⊆ A
  let W := R.filter fun C => C ⊆ B
  have hu : Packing G A U := (BK.Packing.mk ((hr.sub (filter_subset _ _)).blocks) (fun C hc => (mem_filter.mp hc).2) (
    (hr.sub (filter_subset _ _)).disjoint))
  have hw : Packing G B W := (BK.Packing.mk ((hr.sub (filter_subset _ _)).blocks) (fun C hc => (mem_filter.mp hc).2) (
    (hr.sub (filter_subset _ _)).disjoint))
  have hrUW : U ∪ W = R := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro C hc
    rcases clq_split hd ha (hr.inside C hc) (hr.blocks C hc).1 with hC | hC
    · exact mem_union_left _ (mem_filter.mpr ⟨hc, hC⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc, hC⟩)
  rw [← hg, ← hrUW, (packValue_union_sep hd ha hu hw).2]
  exact Nat.add_le_add (packValue_le_alpha hu) (packValue_le_alpha hw)

private lemma connected_of_no_cut {H : SimpleGraph V}
    (hn : Nonempty V) (hc : ∀ A : Finset V, A.Nonempty → A ≠ univ → ¬ Anticomplete H A (univ \ A)) :
    H.Connected := by
  let _ : Nonempty V := hn
  refine SimpleGraph.Connected.mk ?_
  intro x y
  by_contra hxy
  let S := univ.filter (H.Reachable x)
  have hs : S.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩⟩
  have hy : y ∉ S := fun h => hxy (mem_filter.mp h).2
  exact hc S hs (fun h => hy (h.symm ▸ mem_univ _)) (by
    intro a ha b hb hab
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp ha).2.trans hab.reachable⟩))

/-- The parts obtained by contracting the packs and, when nonempty, the unpacked set. -/
private def contractionParts (Y : Finset V) (P : Finset (Finset V)) : Finset (Finset V) :=
  if (unpacked Y P).Nonempty then insert (unpacked Y P) P else P

private lemma contraction_parts {Y : Finset V} {P : Finset (Finset V)} (hP : Packing G Y P)
    (hY : Y.Nonempty) :
    let N := contractionParts Y P
    (∀ A ∈ N, A ⊆ Y ∧ A.Nonempty) ∧
    (∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B) ∧
    ∀ v ∈ Y, ∃ A ∈ N, v ∈ A := by
  dsimp only
  have hun : ∀ B ∈ P, Disjoint (unpacked Y P) B := by
    intro B hB
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      (mem_sdiff.mp ha).2 (mem_covered.mpr ⟨B, hB, hb⟩)
  have hblock : ∀ A ∈ P, A ⊆ Y ∧ A.Nonempty := fun A hA =>
    ⟨hP.inside A hA, card_pos.mp (show 0 < A.card by rw [(hP.blocks A hA).2]; decide)⟩
  have hcover : ∀ v ∈ Y, v ∈ covered P ∨ v ∈ unpacked Y P := fun v hv => by
    by_cases h : v ∈ covered P
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨hv, h⟩)
  unfold contractionParts
  split_ifs with hx
  · refine ⟨fun A hA => ?_, fun A hA B hB hne => ?_, fun v hv => ?_⟩
    · rcases mem_insert.mp hA with rfl | ha
      · exact ⟨sdiff_subset, hx⟩
      · exact hblock A ha
    · rcases mem_insert.mp hA with rfl | ha <;> rcases mem_insert.mp hB with hb | hb
      · exact False.elim (hne hb.symm)
      · exact hun B hb
      · exact hb ▸ (hun A ha).symm
      · exact hP.disjoint A ha B hb hne
    · rcases hcover v hv with hc | hu
      · obtain ⟨A, ha, hvA⟩ := mem_covered.mp hc
        exact ⟨A, mem_insert_of_mem ha, hvA⟩
      · exact ⟨_, mem_insert_self _ _, hu⟩
  · refine ⟨hblock, hP.disjoint, fun v hv => ?_⟩
    exact mem_covered.mp ((hcover v hv).resolve_right fun h => hx ⟨v, h⟩)

private lemma contractionParts_card {Y : Finset V} {P : Finset (Finset V)} (hP : Packing G Y P) :
    (contractionParts Y P).card = P.card + if (unpacked Y P).Nonempty then 1 else 0 := by
  unfold contractionParts
  split_ifs with hn
  · refine card_insert_of_notMem fun h => ?_
    obtain ⟨x, hx⟩ := hn
    exact (mem_sdiff.mp hx).2 (mem_covered.mpr ⟨_, h, hx⟩)
  · omega

private def contraction (G : SimpleGraph V) (N : Finset (Finset V)) : SimpleGraph ↥N where
  Adj A B := A ≠ B ∧ ∃ a ∈ A.val, ∃ b ∈ B.val, G.Adj a b
  symm := ⟨by
    rintro A B ⟨hne, a, ha, b, hb, hadj⟩
    exact ⟨hne.symm, b, hb, a, ha, hadj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

set_option maxHeartbeats 1000000 in
private lemma partition_contraction {Y : Finset V} (hY : ConnectedOn G Y)
    (N : Finset (Finset V)) (hparts : ∀ A ∈ N, A ⊆ Y ∧ A.Nonempty)
    (hdisjoint : ∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B)
    (hcover : ∀ v ∈ Y, ∃ A ∈ N, v ∈ A)
    (E : Finset (Sym2 V))
    (hE : ∀ a ∈ Y, ∀ b ∈ Y, G.Adj a b → (∀ C ∈ N, a ∈ C → b ∉ C) → s(a, b) ∈ E) :
    (contraction G N).Connected ∧ (contraction G N).edgeFinset.card ≤ E.card ∧
      N.card ≤ E.card + 1 := by
  have hN : Nonempty ↥N := by
    obtain ⟨v, hv⟩ := hY.1
    obtain ⟨A, ha, _⟩ := hcover v hv
    exact ⟨⟨A, ha⟩⟩
  let H := contraction G N
  have hH : H.Connected := connected_of_no_cut hN (by
    intro A hA hn hcut
    let W := A.biUnion Subtype.val
    have hW : W ⊆ Y := by
      intro x hx
      obtain ⟨B, _, hxB⟩ := mem_biUnion.mp hx
      exact (hparts B.val B.property).1 hxB
    have hwne : W.Nonempty := by
      obtain ⟨B, hb⟩ := hA
      obtain ⟨v, hv⟩ := (hparts B.val B.property).2
      exact ⟨v, mem_biUnion.mpr ⟨B, hb, hv⟩⟩
    have hwproper : W ≠ Y := by
      obtain ⟨B, _, hb⟩ := not_subset.mp (show ¬ (univ : Finset ↥N) ⊆ A from fun hh =>
        hn (Subset.antisymm (subset_univ _) hh))
      obtain ⟨v, hv⟩ := (hparts B.val B.property).2
      intro he
      obtain ⟨C, hc, hvC⟩ := mem_biUnion.mp (he.symm ▸ (hparts B.val B.property).1 hv : v ∈ W)
      have hCB : C.val ≠ B.val := fun e => hb (Subtype.ext e ▸ hc)
      exact Finset.disjoint_left.mp (hdisjoint C.val C.property B.val B.property hCB) hvC hv
    apply hY.2 W hW hwne hwproper
    intro x hx y hy hxy
    obtain ⟨A', ha', hxA⟩ := mem_biUnion.mp hx
    obtain ⟨B, hb, hyB⟩ := hcover y (mem_sdiff.mp hy).1
    let B' : ↥N := ⟨B, hb⟩
    have hnB : B' ∉ A := fun hh => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨B', hh, hyB⟩)
    have hne : A' ≠ B' := fun e => hnB (e ▸ ha')
    exact hcut A' ha' B' (mem_sdiff.mpr ⟨mem_univ _, hnB⟩) ⟨hne, x, hxA, y, hyB, hxy⟩)
  let owner (v : V) : ↥N := if hv : v ∈ Y then
    ⟨Classical.choose (hcover v hv), (Classical.choose_spec (hcover v hv)).1⟩
    else Classical.choice hN
  have owner_eq : ∀ (A : ↥N) (v : V), v ∈ A.val → owner v = A := by
    intro A v hv
    have hvY := (hparts A.val A.property).1 hv
    dsimp [owner]
    rw [dif_pos hvY]
    apply Subtype.ext
    by_contra hn
    exact Finset.disjoint_left.mp (hdisjoint _ (Classical.choose_spec (hcover v hvY)).1 _ A.property hn)
      (Classical.choose_spec (hcover v hvY)).2 hv
  have hsurj : Set.SurjOn (Sym2.map owner) ↑E ↑H.edgeFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ A B =>
      obtain ⟨hne, a, ha, b, hb, hab⟩ := H.mem_edgeFinset.mp he
      have hay := (hparts A.val A.property).1 ha
      have hby := (hparts B.val B.property).1 hb
      have hshare : ∀ C ∈ N, a ∈ C → b ∈ C → False := by
        intro C hC haC hbC
        exact hne ((owner_eq ⟨C, hC⟩ a haC).symm.trans (owner_eq A a ha) |>.symm.trans
          ((owner_eq ⟨C, hC⟩ b hbC).symm.trans (owner_eq B b hb)))
      refine ⟨s(a, b), hE a hay b hby hab hshare, ?_⟩
      rw [Sym2.map_mk, owner_eq A a ha, owner_eq B b hb]
  have h1 := card_le_card_of_surjOn _ hsurj
  have h2 := hH.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    Fintype.card_coe] at h2
  exact ⟨hH, h1, h2.trans (Nat.add_le_add_right h1 _)⟩

private lemma contraction_facts {Y : Finset V} {P : Finset (Finset V)}
    (hY : ConnectedOn G Y) (hP : Packing G Y P) :
    let N := contractionParts Y P
    (contraction G N).Connected ∧ (contraction G N).edgeFinset.card ≤ (packingCrossEdges G Y P).card ∧
      N.card ≤ (packingCrossEdges G Y P).card + 1 := by
  obtain ⟨hparts, hdisjoint, hcover⟩ := contraction_parts hP hY.1
  refine partition_contraction hY (contractionParts Y P) hparts hdisjoint hcover _ ?_
  intro a ha b hb hab hshare
  refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hab, ha, hb⟩, fun he => ?_⟩
  rcases mem_union.mp he with he | he
  · obtain ⟨_, ha', hb'⟩ := mem_inducedEdges.mp he
    exact hshare _ (by
      rw [contractionParts, if_pos (show (unpacked Y P).Nonempty from ⟨a, ha'⟩)]
      exact mem_insert_self _ _) ha' hb'
  · obtain ⟨C, hC, he⟩ := mem_biUnion.mp he
    obtain ⟨_, ha', hb'⟩ := mem_inducedEdges.mp he
    exact hshare C (by
      unfold contractionParts
      split
      · exact mem_insert_of_mem hC
      · exact hC) ha' hb'

def TreeOfPacks (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : Prop :=
  ConnectedOn G Y ∧ ∃ P, Packing G Y P ∧ unpacked Y P = ∅ ∧
    (packingCrossEdges G Y P).card + 1 = P.card

/-- A tree component of the induced graph on Y, represented by its vertex set. -/
def TreeComponent (G : SimpleGraph V) [DecidableRel G.Adj] (Y C : Finset V) : Prop :=
  C ⊆ Y ∧ TreeOfPacks G C ∧ Anticomplete G C (Y \ C)

def treeComponents (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : Finset (Finset V) :=
  univ.filter (TreeComponent G Y)

def treeCount (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : ℕ :=
  (treeComponents G Y).card

@[simp] lemma mem_treeComponents {Y C : Finset V} :
    C ∈ treeComponents G Y ↔ TreeComponent G Y C := by simp [treeComponents]

private lemma alpha_connected {Y : Finset V} (hY : ConnectedOn G Y) :
    alpha G Y = edgeCount G Y + if TreeOfPacks G Y then 1 else 0 := by
  obtain ⟨P, hp, he⟩ := exists_maximizingPacking (G := G) Y
  have hb := packing_value_balance hp
  have hc := (contraction_facts hY hp).2.2
  rw [contractionParts_card hp] at hc
  by_cases ht : TreeOfPacks G Y
  · obtain ⟨_, Q, hQ, hf, hcross⟩ := ht
    have hval := packing_value_balance hQ
    have hle := packValue_le_alpha hQ
    rw [if_pos (show TreeOfPacks G Y from ⟨hY, Q, hQ, hf, hcross⟩)]
    split_ifs at hc <;> omega
  · rw [if_neg ht]
    have hα := edgeCount_le_alpha (G := G) Y
    split_ifs at hc with hu
    · omega
    · have hpc : P.card ≤ (packingCrossEdges G Y P).card := by
        by_contra hn
        have hEq : (packingCrossEdges G Y P).card + 1 = P.card := by omega
        exact ht ⟨hY, P, hp, not_nonempty_iff_eq_empty.mp hu, hEq⟩
      omega

private lemma Anticomplete.union_right {A B C : Finset V}
    (h : Anticomplete G A B) (h' : Anticomplete G A C) : Anticomplete G A (B ∪ C) :=
  fun x hx y hy => (mem_union.mp hy).elim (h x hx y) (h' x hx y)

private lemma connected_split {A B C : Finset V} (hc : ConnectedOn G C)
    (hab : Anticomplete G A B) (h : C ⊆ A ∪ B) : C ⊆ A ∨ C ⊆ B := by
  by_cases ha : C ⊆ A
  · exact Or.inl ha
  by_cases hb : C ⊆ B
  · exact Or.inr hb
  exfalso
  obtain ⟨a, haC, haB⟩ := not_subset.mp hb
  obtain ⟨b, hbC, hbA⟩ := not_subset.mp ha
  have hAa := (mem_union.mp (h haC)).resolve_right haB
  apply hc.2 (C ∩ A) inter_subset_left ⟨a, mem_inter.mpr ⟨haC, hAa⟩⟩
    (fun e => hbA (mem_inter.mp (e.symm ▸ hbC)).2)
  exact hab.mono inter_subset_right (fun v hv =>
    (mem_union.mp (h (mem_sdiff.mp hv).1)).resolve_left
      (fun hA => (mem_sdiff.mp hv).2 (mem_inter.mpr ⟨(mem_sdiff.mp hv).1, hA⟩)))

private lemma treeComponents_sep {A B : Finset V} (hd : Disjoint A B) (ha : Anticomplete G A B) :
    treeComponents G (A ∪ B) = treeComponents G A ∪ treeComponents G B := by
  have lift : ∀ X Z : Finset V, Anticomplete G X Z → ∀ C,
      TreeComponent G X C → TreeComponent G (X ∪ Z) C := by
    intro X Z hXZ C hC
    refine ⟨hC.1.trans subset_union_left, hC.2.1, ?_⟩
    apply (hC.2.2.union_right (hXZ.mono hC.1 Subset.rfl)).mono Subset.rfl
    intro v hv
    obtain ⟨hv, hvC⟩ := mem_sdiff.mp hv
    exact (mem_union.mp hv).elim (fun hx => mem_union_left _ (mem_sdiff.mpr ⟨hx, hvC⟩))
      (fun hz => mem_union_right _ hz)
  ext C
  simp only [mem_union, mem_treeComponents]
  constructor
  · intro hC
    rcases connected_split hC.2.1.1 ha hC.1 with hA | hB
    · exact Or.inl ⟨hA, hC.2.1, hC.2.2.mono Subset.rfl
        (fun _ hx => mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)⟩
    · exact Or.inr ⟨hB, hC.2.1, hC.2.2.mono Subset.rfl
        (fun _ hx => mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)⟩
  · rintro (hC | hC)
    · exact lift A B ha C hC
    · rw [union_comm A B]
      exact lift B A ha.symm C hC

private lemma treeCount_sep {A B : Finset V} (hd : Disjoint A B) (ha : Anticomplete G A B) :
    treeCount G (A ∪ B) = treeCount G A + treeCount G B := by
  unfold treeCount
  rw [treeComponents_sep hd ha, card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro C hA hB
  obtain ⟨x, hx⟩ := (mem_treeComponents.mp hA).2.1.1.1
  exact Finset.disjoint_left.mp hd ((mem_treeComponents.mp hA).1 hx) ((mem_treeComponents.mp hB).1 hx)

private lemma treeCount_connected {Y : Finset V} (hY : ConnectedOn G Y) :
    treeCount G Y = if TreeOfPacks G Y then 1 else 0 := by
  have hself : ∀ C ∈ treeComponents G Y, C = Y := by
    intro C hC
    obtain ⟨hcY, ht, ha⟩ := mem_treeComponents.mp hC
    by_contra hn
    exact hY.2 C hcY ht.1.1 hn ha
  unfold treeCount
  split_ifs with ht
  · have he : treeComponents G Y = {Y} := by
      apply Subset.antisymm (fun C hc => mem_singleton.mpr (hself C hc))
      apply singleton_subset_iff.mpr
      exact mem_treeComponents.mpr ⟨Subset.rfl, ht, by simp [Anticomplete]⟩
    rw [he, card_singleton]
  · apply card_eq_zero.mpr
    exact not_nonempty_iff_eq_empty.mp (by
      rintro ⟨C, hC⟩
      exact ht (hself C hC ▸ (mem_treeComponents.mp hC).2.1))

/-- The potential formula of Lemma 3.1. -/
lemma alpha_eq_edges_add_trees (Y : Finset V) : alpha G Y = edgeCount G Y + treeCount G Y := by
  generalize hn : Y.card = n
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    rcases Y.eq_empty_or_nonempty with rfl | hnY
    · have hv : ∀ P, Packing G (∅ : Finset V) P → P = ∅ := by
        intro P hP
        exact not_nonempty_iff_eq_empty.mp (by
          rintro ⟨B, hB⟩
          have h := card_le_card (hP.inside B hB)
          rw [(hP.blocks B hB).2, card_empty] at h
          omega)
      obtain ⟨P, hp, he⟩ := exists_maximizingPacking (G := G) (∅ : Finset V)
      have ht : treeComponents G (∅ : Finset V) = ∅ := by
        exact not_nonempty_iff_eq_empty.mp (by
          rintro ⟨C, hc⟩
          obtain ⟨x, hx⟩ := (mem_treeComponents.mp hc).2.1.1.1
          exact notMem_empty _ ((mem_treeComponents.mp hc).1 hx))
      rw [hv P hp] at he
      rw [← he]
      simp [packValue, unpacked, covered, treeCount, ht]
    by_cases hY : ConnectedOn G Y
    · rw [alpha_connected hY, treeCount_connected hY]
    · have hsplit : ∃ A ⊆ Y, A.Nonempty ∧ A ≠ Y ∧ Anticomplete G A (Y \ A) := by
        simpa [ConnectedOn, hnY, not_forall] using hY
      obtain ⟨A, ha, hA, hproper, hanti⟩ := hsplit
      let B := Y \ A
      have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hx' => (mem_sdiff.mp hx').2 hx
      have hB : B.Nonempty := by
        obtain ⟨v, hv, hvA⟩ := not_subset.mp (fun h => hproper (Subset.antisymm ha h))
        exact ⟨v, mem_sdiff.mpr ⟨hv, hvA⟩⟩
      have hAB : A ∪ B = Y := by
        apply Subset.antisymm (union_subset ha sdiff_subset)
        intro x hx
        by_cases hh : x ∈ A
        · exact mem_union_left _ hh
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hh⟩)
      have hsize := card_union_of_disjoint hd
      rw [hAB, hn] at hsize
      have h1 := ih A.card (by have := card_pos.mpr hB; omega) A rfl
      have h2 := ih B.card (by have := card_pos.mpr hA; omega) B rfl
      rw [← hAB, alpha_union_of_anticomplete hd hanti, edgeCount_union_of_anticomplete hd hanti,
        treeCount_sep hd hanti, h1, h2]
      omega

/-- Formula (3) in Lemma 3.1. -/
lemma marginal_ordinary {Y : Finset V} {x : V} (hx : x ∈ ordinary G Y) :
    marginal G Y x = ((nb G (ordinary G Y) x).card : ℤ) - treeCount G ((ordinary G Y).erase x) := by
  rw [marginal_ordinary_excess hx, alpha_eq_edges_add_trees]
  omega

set_option maxHeartbeats 3000000 in
/-- The boundary of any induced tree of four-cliques in the ordinary graph has at least two edges. -/
lemma ordinary_tree_boundary {Y C : Finset V} (hc : C ⊆ ordinary G Y) (ht : TreeOfPacks G C) :
    2 ≤ (inducedEdges G (ordinary G Y) \
      (inducedEdges G C ∪ inducedEdges G (ordinary G Y \ C))).card := by
  obtain ⟨hconn, P, hP, he, hcross⟩ := ht
  have hcov : covered P = C := by
    apply Subset.antisymm hP.covered_subset
    intro x hx
    by_contra hn
    have hh : x ∈ unpacked C P := mem_sdiff.mpr ⟨hx, hn⟩
    rw [he] at hh
    exact notMem_empty _ hh
  have hpN : P.Nonempty := by
    obtain ⟨x, hx⟩ := hconn.1
    obtain ⟨B, hb, _⟩ := mem_covered.mp (hcov.symm ▸ hx)
    exact ⟨B, hb⟩
  let W := ordinary G Y
  let E := inducedEdges G C
  let F := inducedEdges G (W \ C)
  let I := P.biUnion (inducedEdges G)
  have hi : I ⊆ E := by
    intro e he
    obtain ⟨B, hb, he⟩ := mem_biUnion.mp he
    exact inducedEdges_mono (hP.inside B hb) he
  have heW : E ∪ F ⊆ inducedEdges G W :=
    union_subset (inducedEdges_mono hc) (inducedEdges_mono sdiff_subset)
  have hd : Disjoint E F := inducedEdges_disjoint (Finset.disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hy).2 hx)
  have hD : packingCrossEdges G W P = (inducedEdges G W \ (E ∪ F)) ∪ (E \ I) := by
    unfold packingCrossEdges
    change _ \ (inducedEdges G (W \ covered P) ∪ I) = _
    rw [hcov]
    ext e
    have hei : e ∈ I → e ∈ E := fun h => hi h
    have hey : e ∈ E → e ∈ inducedEdges G W := fun h => inducedEdges_mono hc h
    have hEF : e ∈ E → e ∉ F := fun h => Finset.disjoint_left.mp hd h
    constructor
    · intro h
      obtain ⟨hy, hn⟩ := mem_sdiff.mp h
      by_cases he : e ∈ E
      · exact mem_union_right _ (mem_sdiff.mpr ⟨he, fun hi => hn (mem_union_right _ hi)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hy, fun hf => (mem_union.mp hf).elim he (fun hf => hn (mem_union_left _ hf))⟩)
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨hy, hn⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨hy, fun hf => (mem_union.mp hf).elim (fun hF => hn (mem_union_right _ hF)) (fun hI => hn (mem_union_left _ (hei hI)))⟩
      · obtain ⟨he, hn⟩ := mem_sdiff.mp h
        exact mem_sdiff.mpr ⟨hey he, fun hf => (mem_union.mp hf).elim (hEF he) hn⟩
  have hiC : packingCrossEdges G C P = E \ I := by
    unfold packingCrossEdges
    rw [he]
    simp [E, I, inducedEdges]
  have hcount := ordinary_cross_gt (hP.mono_set hc) hpN
  change P.card < (packingCrossEdges G W P).card at hcount
  rw [hD, card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hx).2 (mem_union_left _ (mem_sdiff.mp hy).1)), ← hiC] at hcount
  change 2 ≤ (inducedEdges G W \ (E ∪ F)).card
  omega

/-- The unordered edges crossing a vertex cut. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) : Finset (Sym2 V) :=
  inducedEdges G S \ (inducedEdges G A ∪ inducedEdges G (S \ A))

lemma mem_cutEdges {S A : Finset V} {a b : V} :
    s(a, b) ∈ cutEdges G S A ↔ G.Adj a b ∧
      (a ∈ S ∧ b ∈ S) ∧ ((a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A)) := by
  simp only [cutEdges, mem_sdiff, mem_union, mem_inducedEdges]
  tauto

namespace Critical4

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

lemma nonempty (h : Critical4 J S) : S.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  exact h.noColor (fun _ => 0) (by simp [PC])

lemma min_degree (h : Critical4 J S) {x : V} (hx : x ∈ S) : 4 ≤ (nb J S x).card := by
  by_contra hn
  obtain ⟨c, hc⟩ := h.vertexMinimal (S.erase x) (erase_subset _ _) (fun he =>
    notMem_erase x S (he.symm ▸ hx))
  have hcard : ((nb J S x).image c).card < (univ : Finset (Fin 4)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨t, _, ht⟩ := not_subset.mp (fun hsub => (not_le_of_gt hcard) (card_le_card hsub))
  let new : V → Fin 4 := fun v => if v = x then t else c v
  apply h.noColor new
  intro a ha b hb hab
  by_cases hax : a = x
  · subst a
    have hbx : b ≠ x := hab.ne.symm
    simp only [new, if_pos rfl, if_neg hbx]
    exact fun he => ht (mem_image.mpr ⟨b, mem_nb.mpr ⟨hb, hab⟩, he.symm⟩)
  · by_cases hbx : b = x
    · subst b
      simp only [new, if_pos rfl, if_neg hax]
      exact fun he => ht (mem_image.mpr ⟨a, mem_nb.mpr ⟨ha, hab.symm⟩, he⟩)
    · simpa only [new, if_neg hax, if_neg hbx] using
        hc a (mem_erase.mpr ⟨hax, ha⟩) b (mem_erase.mpr ⟨hbx, hb⟩) hab

lemma card_ge_five (h : Critical4 J S) : 5 ≤ S.card := by
  obtain ⟨x, hx⟩ := h.nonempty
  have h1 := h.min_degree hx
  have h2 : nb J S x ⊆ S.erase x := fun _ hx =>
    mem_erase.mpr ⟨(mem_nb.mp hx).2.ne.symm, (mem_nb.mp hx).1⟩
  have hh := card_le_card h2
  rw [card_erase_of_mem hx] at hh
  omega

lemma clique_of_card_five (h : Critical4 J S) (hS : S.card = 5) : Clq J S := by
  intro a ha b hb hab
  have h1 := h.min_degree ha
  have hsub : nb J S a ⊆ S.erase a := fun _ hx =>
    mem_erase.mpr ⟨(mem_nb.mp hx).2.ne.symm, (mem_nb.mp hx).1⟩
  have he := eq_of_subset_of_card_le hsub (show (S.erase a).card ≤ (nb J S a).card by
    rw [card_erase_of_mem ha, hS]; omega)
  exact (mem_nb.mp (he.symm ▸ mem_erase.mpr ⟨hab.symm, hb⟩)).2

lemma cut_ge_four (h : Critical4 J S) {A : Finset V}
    (ha : A ⊆ S) (hne : A.Nonempty) (hproper : A ≠ S) :
    4 ≤ (cutEdges J S A).card := by
  by_contra hn
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨c, hc⟩ := h.vertexMinimal A ha hproper
  obtain ⟨d, hd⟩ := h.vertexMinimal (S \ A) sdiff_subset (fun he =>
    (mem_sdiff.mp (he.symm ▸ ha ha₀)).2 ha₀)
  let forbid : Sym2 V → Fin 4 := Sym2.lift ⟨fun a b =>
    if a ∈ A ∧ b ∉ A then c a - d b else if b ∈ A ∧ a ∉ A then c b - d a else 0,
    by intro a b; by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]⟩
  have hsmall : ((cutEdges J S A).image forbid).card < (univ : Finset (Fin 4)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨k, _, hk⟩ := not_subset.mp (fun hsub => (not_le_of_gt hsmall) (card_le_card hsub))
  let color : V → Fin 4 := fun v => if v ∈ A then c v else d v + k
  have hcross : ∀ a ∈ A, ∀ b ∈ S, b ∉ A → J.Adj a b → color a ≠ color b := by
    intro a haA b hbS hbA hab he
    simp only [color, if_pos haA, if_neg hbA] at he
    have hf : forbid s(a, b) = c a - d b := by simp [forbid, haA, hbA]
    have hforbidden : forbid s(a, b) = k := by
      rw [hf, he, add_comm (d b) k, add_sub_cancel_right]
    exact hk (mem_image.mpr ⟨s(a, b),
      mem_cutEdges.mpr ⟨hab, ⟨ha haA, hbS⟩, Or.inl ⟨haA, hbA⟩⟩, hforbidden⟩)
  apply h.noColor color
  intro a haS b hbS hab
  by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A
  · simpa only [color, if_pos haA, if_pos hbA] using hc a haA b hbA hab
  · exact hcross a haA b hbS hbA hab
  · exact (hcross b hbA a haS haA hab.symm).symm
  · simp only [color, if_neg haA, if_neg hbA]
    exact fun e => hd a (mem_sdiff.mpr ⟨haS, haA⟩) b (mem_sdiff.mpr ⟨hbS, hbA⟩) hab (add_right_cancel e)

lemma connected_erase (h : Critical4 J S) {x : V} (hx : x ∈ S) :
    ConnectedOn J (S.erase x) := by
  have hs := h.card_ge_five
  refine ⟨card_pos.mp (by rw [card_erase_of_mem hx]; omega), ?_⟩
  intro A hA hne hproper hcut
  let B := S.erase x \ A
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hbA⟩ := not_subset.mp (fun hB => hproper (Subset.antisymm hA hB))
  have hxa : x ∉ A := fun h => notMem_erase x S (hA h)
  have hxb : x ∉ B := fun h => notMem_erase x S (mem_sdiff.mp h).1
  have hAS : insert x A ⊆ S := insert_subset hx (hA.trans (erase_subset _ _))
  have hBS : insert x B ⊆ S := insert_subset hx (sdiff_subset.trans (erase_subset _ _))
  obtain ⟨c, hc⟩ := h.vertexMinimal (insert x A) hAS (fun e =>
    (mem_insert.mp (e.symm ▸ mem_of_mem_erase hb)).elim (mem_erase.mp hb).1 hbA)
  obtain ⟨d, hd⟩ := h.vertexMinimal (insert x B) hBS (fun e =>
    (mem_insert.mp (e.symm ▸ mem_of_mem_erase (hA ha))).elim
      (mem_erase.mp (hA ha)).1 (fun h => (mem_sdiff.mp h).2 ha))
  let k := c x - d x
  have hk : d x + k = c x := by dsimp [k]; rw [add_comm, sub_add_cancel]
  let e : V → Fin 4 := fun v => if v ∈ A then c v else d v + k
  have hleft : ∀ v ∈ insert x A, e v = c v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simpa [e, hxa] using hk
    · simp [e, hv]
  have hright : ∀ v ∈ insert x B, e v = d v + k := by
    intro v hv
    have hn : v ∉ A := (mem_insert.mp hv).elim (fun e => e.symm ▸ hxa) (fun h => (mem_sdiff.mp h).2)
    simp [e, hn]
  have hall : S ⊆ insert x A ∪ insert x B := by
    intro v hv
    by_cases h : v = x
    · exact mem_union_left _ (mem_insert.mpr (Or.inl h))
    by_cases hvA : v ∈ A
    · exact mem_union_left _ (mem_insert_of_mem hvA)
    · exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h, hv⟩, hvA⟩))
  apply h.noColor e
  intro u hu v hv huv
  rcases mem_union.mp (hall hu) with hU | hU <;> rcases mem_union.mp (hall hv) with hV | hV
  · simpa [hleft u hU, hleft v hV] using hc u hU v hV huv
  · rcases mem_insert.mp hU with huEq | huA
    · subst u
      rw [hright x (mem_insert_self _ _), hright v hV]
      exact fun e => hd x (mem_insert_self _ _) v hV huv (add_right_cancel e)
    rcases mem_insert.mp hV with hvEq | hvB
    · subst v
      rw [hleft u (mem_insert_of_mem huA), hleft x (mem_insert_self _ _)]
      exact hc u (mem_insert_of_mem huA) x (mem_insert_self _ _) huv
    · exact False.elim (hcut u huA v hvB huv)
  · rcases mem_insert.mp hU with huEq | huB
    · subst u
      rw [hleft x (mem_insert_self _ _), hleft v hV]
      exact hc x (mem_insert_self _ _) v hV huv
    rcases mem_insert.mp hV with hvEq | hvA
    · subst v
      rw [hright u hU, hright x (mem_insert_self _ _)]
      exact fun e => hd u hU x (mem_insert_self _ _) huv (add_right_cancel e)
    · exact False.elim (hcut v hvA u huB huv.symm)
  · rw [hright u hU, hright v hV]
    exact fun e => hd u hU v hV huv (add_right_cancel e)

end Critical4

private lemma Feasible.drop_cross_bound {Y : Finset V} {P T : Finset (Finset V)}
    (hP : Feasible G Y P) (ht : T ⊆ P) :
    (packingCrossEdges G (unpacked Y (P \ T)) T).card ≤ T.card := by
  have he : P \ (P \ T) = T := by
    ext B
    simp only [mem_sdiff]
    exact ⟨fun h => by tauto, fun h => ⟨ht h, fun hn => hn.2 h⟩⟩
  have hT := hP.1.residual (show P \ T ⊆ P from sdiff_subset)
  rw [he] at hT
  have hh := packing_value_balance hT
  unfold packValue at hh
  change edgeCount G (unpacked Y (P \ T) \ covered T) + 7 * T.card + _ = _ at hh
  rw [← unpacked_without ht] at hh
  have h1 := hP.drop_loss ht
  have h2 := card_sdiff_add_card_eq_card (inducedEdges_mono (G := G)
    (unpacked_anti (Y := Y) (show P \ T ⊆ P from sdiff_subset)))
  change _ + edgeCount G (unpacked Y P) = edgeCount G (unpacked Y (P \ T)) at h2
  omega

private lemma cut_sum {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    {P : Finset (Finset V)} {E : Finset (Sym2 V)} (he : ∀ A ∈ P, cutEdges J S A ⊆ E) :
    ∑ A ∈ P, (cutEdges J S A).card =
      ∑ e ∈ E, (P.filter fun A => e ∈ cutEdges J S A).card := by
  calc
    _ = ∑ A ∈ P, ∑ e ∈ E, if e ∈ cutEdges J S A then 1 else 0 := by
      apply sum_congr rfl
      intro A hA
      rw [← sum_filter, sum_const_nat (fun _ _ => rfl), Nat.mul_one,
        filter_mem_eq_inter, inter_eq_right.mpr (he A hA)]
    _ = ∑ e ∈ E, ∑ A ∈ P, if e ∈ cutEdges J S A then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, sum_const_nat (fun _ _ => rfl), Nat.mul_one]

private lemma containing_card {P : Finset (Finset V)}
    (hp : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) (x : V) :
    (P.filter fun A => x ∈ A).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha, hxA⟩ := mem_filter.mp ha
  obtain ⟨hb, hxB⟩ := mem_filter.mp hb
  by_contra hn
  exact Finset.disjoint_left.mp (hp A ha B hb hn) hxA hxB

private lemma cut_multiplicity {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    {P : Finset (Finset V)} (hp : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) (e : Sym2 V) :
    (P.filter fun A => e ∈ cutEdges J S A).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hsub : (P.filter fun A => s(a, b) ∈ cutEdges J S A) ⊆
        (P.filter fun A => a ∈ A) ∪ (P.filter fun A => b ∈ A) := by
      intro A hA
      obtain ⟨ha, he⟩ := mem_filter.mp hA
      rcases (mem_cutEdges.mp he).2.2 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨ha, h.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha, h.1⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h1 := containing_card hp a
    have h2 := containing_card hp b
    omega

private lemma cut_multiplicity_incident {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    {P : Finset (Finset V)} (hp : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    {x : V} (hx : x ∉ covered P) {e : Sym2 V} (he : x ∈ e) :
    (P.filter fun A => e ∈ cutEdges J S A).card ≤ 1 := by
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp he
  have hsub : (P.filter fun A => s(x, b) ∈ cutEdges J S A) ⊆
      (P.filter fun A => b ∈ A) := by
    intro A hA
    obtain ⟨ha, he⟩ := mem_filter.mp hA
    have h := (mem_cutEdges.mp he).2.2
    exact mem_filter.mpr ⟨ha, (h.resolve_left fun h => hx (mem_covered.mpr ⟨A, ha, h.1⟩)).1⟩
  exact (card_le_card hsub).trans (containing_card hp b)

private lemma sum_cut_ge {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (h : Critical4 J S) {P : Finset (Finset V)}
    (hne : ∀ A ∈ P, (S ∩ A).Nonempty ∧ S ∩ A ≠ S) :
    4 * P.card ≤ ∑ A ∈ P, (cutEdges J S A).card := by
  have hs := sum_le_sum (s := P) (fun A ha => h.cut_ge_four
    (inter_subset_left : S ∩ A ⊆ S) (hne A ha).1 (hne A ha).2)
  rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm P.card] at hs
  refine hs.trans_eq (sum_congr rfl fun A _ => ?_)
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [mem_cutEdges, mem_inter]
    tauto

lemma Critical4.subset_ordinary {J : SimpleGraph V} [DecidableRel J.Adj] {S Y : Finset V}
    (h : Critical4 J S) (hJG : J ≤ G) (hSY : S ⊆ Y) : S ⊆ ordinary G Y := by
  let R := red G Y
  let T := R.filter fun A => (S ∩ A).Nonempty
  let U := unpacked Y (R \ T)
  let E := packingCrossEdges G U T
  have ht : T ⊆ R := filter_subset _ _
  have hr := red_packing (G := G) Y
  have hT : Packing G Y T := hr.sub ht
  have hmax := red_maximizes (G := G) Y
  change packValue G Y R = alpha G Y at hmax
  have hUB := (feasible_of_maximizing hr hmax).drop_cross_bound ht
  change E.card ≤ T.card at hUB
  have hSU : S ⊆ U := by
    intro x hx
    refine mem_sdiff.mpr ⟨hSY hx, fun hh => ?_⟩
    obtain ⟨B, hb, hxB⟩ := mem_covered.mp hh
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,
      ⟨x, mem_inter.mpr ⟨hx, hxB⟩⟩⟩)
  have hcuts : ∀ A ∈ T, cutEdges J S A ⊆ E := by
    intro A ha e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ⟨haS, hbS⟩, hsides⟩ := mem_cutEdges.mp he
      refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hJG hab, hSU haS, hSU hbS⟩, fun h => ?_⟩
      rcases mem_union.mp h with h | h
      · have h' := (mem_inducedEdges.mp h).2
        rcases hsides with hsides | hsides
        · exact (mem_sdiff.mp h'.1).2 (mem_covered.mpr ⟨A, ha, hsides.1⟩)
        · exact (mem_sdiff.mp h'.2).2 (mem_covered.mpr ⟨A, ha, hsides.1⟩)
      · obtain ⟨B, hb, he⟩ := mem_biUnion.mp h
        have h' := (mem_inducedEdges.mp he).2
        have hne : A ≠ B := fun e => hsides.elim (fun h => h.2 (e.symm ▸ h'.2))
          (fun h => h.2 (e.symm ▸ h'.1))
        exact hsides.elim (fun h => Finset.disjoint_left.mp (hT.disjoint A ha B hb hne) h.1 h'.1)
          (fun h => Finset.disjoint_left.mp (hT.disjoint A ha B hb hne) h.1 h'.2)
  have hsmall : ∀ A ∈ T, (S ∩ A).Nonempty ∧ S ∩ A ≠ S := by
    intro A hA
    refine ⟨(mem_filter.mp hA).2, fun e => ?_⟩
    have hSA : S ⊆ A := e ▸ inter_subset_right
    have h1 := card_le_card hSA
    have h2 := h.card_ge_five
    rw [(hT.blocks A hA).2] at h1
    omega
  have hLo := sum_cut_ge h hsmall
  rw [cut_sum hcuts] at hLo
  have hHi := sum_le_sum (s := E) (fun e _ => cut_multiplicity (J := J) (S := S) hT.disjoint e)
  rw [sum_const_nat (fun _ _ => rfl)] at hHi
  have hT0 : T.card = 0 := by omega
  intro x hx
  refine mem_sdiff.mpr ⟨hSY hx, fun hCov => ?_⟩
  obtain ⟨A, ha, hxA⟩ := mem_covered.mp hCov
  have hAT : A ∈ T := mem_filter.mpr ⟨ha, ⟨x, mem_inter.mpr ⟨hx, hxA⟩⟩⟩
  have := card_pos.mpr ⟨A, hAT⟩
  omega

lemma crossEdges_subtree_bound {C : Finset V} {P T : Finset (Finset V)}
    (hc : ConnectedOn G C) (hP : Packing G C P) (hfull : unpacked C P = ∅)
    (hcross : (packingCrossEdges G C P).card + 1 = P.card)
    (hT : T ⊆ P) (hn : T.Nonempty) :
    (packingCrossEdges G C P ∩ inducedEdges G (covered T)).card + 1 ≤ T.card := by
  let U := covered T
  let N := insert U (P \ T)
  let E := packingCrossEdges G C P \ inducedEdges G U
  have hU := (hP.sub hT).covered_subset
  have huN : U.Nonempty := by
    obtain ⟨B, hB⟩ := hn
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < B.card by rw [(hP.blocks B (hT hB)).2]; decide)
    exact ⟨v, mem_covered.mpr ⟨B, hB, hv⟩⟩
  have hdis : ∀ A ∈ P \ T, Disjoint A U := by
    intro A hA
    apply Finset.disjoint_left.mpr
    intro v hvA hv
    obtain ⟨B, hb, hvB⟩ := mem_covered.mp hv
    obtain ⟨hAP, hnA⟩ := mem_sdiff.mp hA
    exact Finset.disjoint_left.mp (hP.disjoint A hAP B (hT hb) (fun e => hnA (e.symm ▸ hb))) hvA hvB
  have hnU : U ∉ P \ T := fun h =>
    Finset.disjoint_left.mp (hdis U h) huN.choose_spec huN.choose_spec
  have hparts : ∀ A ∈ N, A ⊆ C ∧ A.Nonempty := by
    intro A hA
    rcases mem_insert.mp hA with rfl | hA
    · exact ⟨hU, huN⟩
    · have ha := (mem_sdiff.mp hA).1
      exact ⟨hP.inside A ha, card_pos.mp (show 0 < A.card by rw [(hP.blocks A ha).2]; decide)⟩
  have hpartdis : ∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    rcases mem_insert.mp hA with rfl | hA
    · rcases mem_insert.mp hB with rfl | hB
      · exact False.elim (hAB rfl)
      · exact (hdis B hB).symm
    · rcases mem_insert.mp hB with rfl | hB
      · exact hdis A hA
      · exact hP.disjoint A ((mem_sdiff.mp hA).1) B ((mem_sdiff.mp hB).1) hAB
  have hcover : ∀ x ∈ C, ∃ B ∈ N, x ∈ B := by
    intro x hx
    have hxP : x ∈ covered P := by
      by_contra hn
      have hh : x ∈ unpacked C P := mem_sdiff.mpr ⟨hx, hn⟩
      rw [hfull] at hh
      exact notMem_empty _ hh
    obtain ⟨B, hB, hxB⟩ := mem_covered.mp hxP
    by_cases hBT : B ∈ T
    · exact ⟨U, mem_insert_self _ _, mem_covered.mpr ⟨B, hBT, hxB⟩⟩
    · exact ⟨B, mem_insert_of_mem (mem_sdiff.mpr ⟨hB, hBT⟩), hxB⟩
  have hb := (partition_contraction hc N hparts hpartdis hcover E (by
    intro a ha b hb hab hsep
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hab, ha, hb⟩, ?_⟩, ?_⟩
    · intro h
      rcases mem_union.mp h with h | h
      · rw [hfull] at h
        exact notMem_empty _ (mem_inducedEdges.mp h).2.1
      · obtain ⟨B, hbP, heB⟩ := mem_biUnion.mp h
        obtain ⟨_, haB, hbB⟩ := mem_inducedEdges.mp heB
        by_cases hbT : B ∈ T
        · exact hsep U (mem_insert_self _ _) (mem_covered.mpr ⟨B, hbT, haB⟩)
            (mem_covered.mpr ⟨B, hbT, hbB⟩)
        · exact hsep B (mem_insert_of_mem (mem_sdiff.mpr ⟨hbP, hbT⟩)) haB hbB
    · intro h
      obtain ⟨_, haU, hbU⟩ := mem_inducedEdges.mp h
      exact hsep U (mem_insert_self _ _) haU hbU)).2.2
  change (insert U (P \ T)).card ≤ E.card + 1 at hb
  rw [card_insert_of_notMem hnU] at hb
  have hcnt := card_sdiff_add_card_eq_card hT
  have hedges := card_sdiff_add_card_inter (packingCrossEdges G C P) (inducedEdges G U)
  change E.card + (packingCrossEdges G C P ∩ inducedEdges G U).card =
    (packingCrossEdges G C P).card at hedges
  change (packingCrossEdges G C P ∩ inducedEdges G U).card + 1 ≤ T.card
  omega

private lemma subset_treeComponent {C T Y : Finset V} (hc : TreeComponent G Y C)
    (ht : ConnectedOn G T) (hTY : T ⊆ Y) (hi : (T ∩ C).Nonempty) : T ⊆ C := by
  have h : T ⊆ C ∪ (Y \ C) := by
    intro v hv
    by_cases hh : v ∈ C
    · exact mem_union_left _ hh
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hTY hv, hh⟩)
  apply (connected_split ht hc.2.2 h).resolve_right
  obtain ⟨v, hv⟩ := hi
  exact fun hs => (mem_sdiff.mp (hs (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2

lemma treeComponents_disjoint {Y : Finset V} :
    (treeComponents G Y : Set (Finset V)).PairwiseDisjoint id := by
  intro C hc D hd hne
  apply Finset.disjoint_left.mpr
  intro x hxC hxD
  have hc := mem_treeComponents.mp hc
  have hd := mem_treeComponents.mp hd
  exact hne (Subset.antisymm (subset_treeComponent hd hc.2.1.1 hc.1 ⟨x, mem_inter.mpr ⟨hxC, hxD⟩⟩)
    (subset_treeComponent hc hd.2.1.1 hd.1 ⟨x, mem_inter.mpr ⟨hxD, hxC⟩⟩))

private lemma ordinary_tree_neighbors {Y C : Finset V} {x : V}
    (hx : x ∈ ordinary G Y) (hc : TreeComponent G ((ordinary G Y).erase x) C) :
    2 ≤ (nb G C x).card := by
  let W := ordinary G Y
  have hcx : x ∉ C := fun h => notMem_erase x _ (hc.1 h)
  have hCW : C ⊆ W := hc.1.trans (erase_subset _ _)
  have hb := ordinary_tree_boundary hCW hc.2.1
  let f : V → Sym2 V := fun y => s(x, y)
  have hs : inducedEdges G W \ (inducedEdges G C ∪ inducedEdges G (W \ C)) ⊆
      (nb G C x).image f := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hE, hN⟩ := mem_sdiff.mp he
      obtain ⟨hab, haW, hbW⟩ := mem_inducedEdges.mp hE
      have hcases : (a ∈ C ∧ b ∉ C) ∨ (b ∈ C ∧ a ∉ C) := by
        have hn1 : ¬ (a ∈ C ∧ b ∈ C) := fun h =>
          hN (mem_union_left _ (mem_inducedEdges.mpr ⟨hab, h.1, h.2⟩))
        have hn2 : ¬ (a ∉ C ∧ b ∉ C) := fun h =>
          hN (mem_union_right _ (mem_inducedEdges.mpr ⟨hab, mem_sdiff.mpr ⟨haW, h.1⟩,
            mem_sdiff.mpr ⟨hbW, h.2⟩⟩))
        tauto
      rcases hcases with ⟨haC, hbC⟩ | ⟨hbC, haC⟩
      · have he : b = x := by
          by_contra hn
          exact hc.2.2 a haC b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn, hbW⟩, hbC⟩) hab
        subst b
        exact mem_image.mpr ⟨a, mem_nb.mpr ⟨haC, hab.symm⟩, Sym2.eq_swap⟩
      · have he : a = x := by
          by_contra hn
          exact hc.2.2 b hbC a (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn, haW⟩, haC⟩) hab.symm
        subst a
        exact mem_image.mpr ⟨b, mem_nb.mpr ⟨hbC, hab⟩, rfl⟩
  exact hb.trans ((card_le_card hs).trans card_image_le)

private lemma Critical4.degree_ge_six_in_tree {J : SimpleGraph V} [DecidableRel J.Adj]
    {S C : Finset V} (h : Critical4 J S) (hJG : J ≤ G) (hS6 : 6 ≤ S.card)
    {x : V} (hx : x ∈ S) (hxc : x ∉ C) (hSC : S.erase x ⊆ C)
    (hTree : TreeOfPacks G C) : 6 ≤ (nb J S x).card := by
  obtain ⟨hc, P, hP, hfull, hcross⟩ := hTree
  let S₀ := S.erase x
  let T := P.filter fun A => (S₀ ∩ A).Nonempty
  have hTP : T ⊆ P := filter_subset _ _
  have hT := hP.sub hTP
  have hS0Cov : S₀ ⊆ covered T := by
    intro v hv
    have hvP : v ∈ covered P := by
      by_contra hn
      have hh : v ∈ unpacked C P := mem_sdiff.mpr ⟨hSC hv, hn⟩
      rw [hfull] at hh
      exact notMem_empty _ hh
    obtain ⟨A, ha, hvA⟩ := mem_covered.mp hvP
    exact mem_covered.mpr ⟨A, mem_filter.mpr ⟨ha, ⟨v, mem_inter.mpr ⟨hv, hvA⟩⟩⟩, hvA⟩
  have hT2 : 2 ≤ T.card := by
    by_contra hn
    have hh : 5 ≤ S₀.card := by change 5 ≤ (S.erase x).card; rw [card_erase_of_mem hx]; omega
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S₀.card by omega)
    obtain ⟨A, ha, _⟩ := mem_covered.mp (hS0Cov hv)
    have hSA : S₀ ⊆ A := by
      intro u hu
      obtain ⟨B, hb, huB⟩ := mem_covered.mp (hS0Cov hu)
      exact card_le_one.mp (by omega : T.card ≤ 1) B hb A ha ▸ huB
    have hk := card_le_card hSA
    rw [(hT.blocks A ha).2] at hk
    omega
  have hxT : x ∉ covered T := fun h => hxc (hT.covered_subset h)
  let E₀ := packingCrossEdges G C P ∩ inducedEdges G (covered T)
  let Eₓ := (nb J S x).image fun v => s(x, v)
  have hE₀ : E₀.card + 1 ≤ T.card :=
    crossEdges_subtree_bound hc hP hfull hcross hTP (card_pos.mp (by omega))
  have hEₓ : Eₓ.card ≤ (nb J S x).card := card_image_le
  have hdis : Disjoint E₀ Eₓ := by
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨v, _, rfl⟩ := mem_image.mp he'
    exact hxT (mem_inducedEdges.mp (mem_inter.mp he).2).2.1
  have hi : ∀ A ∈ T, (S ∩ A).Nonempty ∧ S ∩ A ≠ S := by
    intro A hA
    obtain ⟨v, hv⟩ := (mem_filter.mp hA).2
    refine ⟨⟨v, mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩⟩, ?_⟩
    intro e
    exact hxc (hT.inside A hA (mem_inter.mp (e.symm ▸ hx)).2)
  have hcuts : ∀ A ∈ T, cutEdges J S A ⊆ E₀ ∪ Eₓ := by
    intro A hA e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ⟨haS, hbS⟩, hsides⟩ := mem_cutEdges.mp he
      by_cases hax : a = x
      · subst a
        exact mem_union_right _ (mem_image.mpr ⟨b, mem_nb.mpr ⟨hbS, hab⟩, rfl⟩)
      by_cases hbx : b = x
      · subst b
        exact mem_union_right _ (mem_image.mpr ⟨a, mem_nb.mpr ⟨haS, hab.symm⟩, Sym2.eq_swap⟩)
      have ha0 : a ∈ S₀ := mem_erase.mpr ⟨hax, haS⟩
      have hb0 : b ∈ S₀ := mem_erase.mpr ⟨hbx, hbS⟩
      refine mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr
        ⟨mem_inducedEdges.mpr ⟨hJG hab, hSC ha0, hSC hb0⟩, ?_⟩,
        mem_inducedEdges.mpr ⟨hJG hab, hS0Cov ha0, hS0Cov hb0⟩⟩)
      intro h
      rcases mem_union.mp h with h | h
      · rw [hfull] at h
        exact notMem_empty _ (mem_inducedEdges.mp h).2.1
      · obtain ⟨B, hbP, heB⟩ := mem_biUnion.mp h
        obtain ⟨_, haB, hbB⟩ := mem_inducedEdges.mp heB
        have hne : A ≠ B := fun e => hsides.elim (fun h => h.2 (e.symm ▸ hbB))
          (fun h => h.2 (e.symm ▸ haB))
        exact hsides.elim
          (fun h => Finset.disjoint_left.mp (hP.disjoint A (hTP hA) B hbP hne) h.1 haB)
          (fun h => Finset.disjoint_left.mp (hP.disjoint A (hTP hA) B hbP hne) h.1 hbB)
  have hLo := sum_cut_ge h hi
  rw [cut_sum hcuts, sum_union hdis] at hLo
  have h1 := sum_le_sum (s := E₀) (fun e _ => cut_multiplicity (J := J) (S := S) hT.disjoint e)
  have h2 := sum_le_sum (s := Eₓ) (fun e he => cut_multiplicity_incident (J := J) (S := S)
    hT.disjoint hxT (e := e) (by
      obtain ⟨v, _, rfl⟩ := mem_image.mp he
      exact Sym2.mem_iff.mpr (Or.inl rfl)))
  rw [sum_const_nat (fun _ _ => rfl)] at h1
  rw [sum_const_nat (fun _ _ => rfl)] at h2
  omega

private lemma Critical4.tree_count_bound {J : SimpleGraph V} [DecidableRel J.Adj] {S Y : Finset V}
    (h : Critical4 J S) (hJG : J ≤ G) (hS6 : 6 ≤ S.card) (hSY : S ⊆ Y) {x : V} (hx : x ∈ S) :
    2 * treeCount G ((ordinary G Y).erase x) + 4 ≤ (nb G (ordinary G Y) x).card := by
  let W := ordinary G Y
  let S₀ := S.erase x
  let P := treeComponents G (W.erase x)
  let T := P.filter fun C => Disjoint S₀ C
  let N := nb J S x
  have hSW : S ⊆ W := h.subset_ordinary hJG hSY
  have hxW := hSW hx
  have hS₀ : S₀ ⊆ W.erase x := fun _ hv =>
    mem_erase.mpr ⟨(mem_erase.mp hv).1, hSW (mem_of_mem_erase hv)⟩
  have hN : N ⊆ S₀ := fun _ hv =>
    mem_erase.mpr ⟨(mem_nb.mp hv).2.ne.symm, (mem_nb.mp hv).1⟩
  have hconn : ConnectedOn G S₀ := by
    have hc := h.connected_erase hx
    exact ⟨hc.1, fun A hA ha hn hc' => hc.2 A hA ha hn
      (fun _ ha _ hb e => hc' _ ha _ hb (hJG e))⟩
  have hT : T ⊆ P := filter_subset _ _
  have hparts : (T : Set (Finset V)).PairwiseDisjoint (fun C => nb G C x) := by
    intro A hA B hB hAB
    exact (treeComponents_disjoint (hT hA) (hT hB) hAB).mono (nb_sub _ _) (nb_sub _ _)
  have hNeigh : ∀ C ∈ T, 2 ≤ (nb G C x).card :=
    fun C hC => ordinary_tree_neighbors hxW (mem_treeComponents.mp (hT hC))
  let E := T.biUnion fun C => nb G C x
  have hEcard : 2 * T.card ≤ E.card := by
    change 2 * T.card ≤ (T.biUnion fun C => nb G C x).card
    rw [card_biUnion hparts]
    have h := sum_le_sum hNeigh
    rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm T.card] at h
    exact h
  have hdis : Disjoint E N := by
    apply Finset.disjoint_left.mpr
    intro v hv hN'
    obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp hv
    exact Finset.disjoint_left.mp (mem_filter.mp hC).2 (hN hN') (nb_sub _ _ hvC)
  have hEN : E ∪ N ⊆ nb G W x := by
    apply union_subset _ (fun _ hv => mem_nb.mpr ⟨hSW (mem_nb.mp hv).1, hJG (mem_nb.mp hv).2⟩)
    intro v hv
    obtain ⟨C, hC, hvC⟩ := mem_biUnion.mp hv
    exact nb_mono ((mem_treeComponents.mp (hT hC)).1.trans (erase_subset _ _)) x hvC
  have htally := card_le_card hEN
  rw [card_union_of_disjoint hdis] at htally
  change 2 * P.card + 4 ≤ (nb G W x).card
  by_cases hmiss : P ⊆ T
  · have hsize := card_le_card hmiss
    have hn4 := h.min_degree hx
    change 4 ≤ N.card at hn4
    omega
  · obtain ⟨C, hC, hnot⟩ := not_subset.mp hmiss
    have hc : TreeComponent G (W.erase x) C := mem_treeComponents.mp hC
    have hhit : (S₀ ∩ C).Nonempty := by
      rw [← not_disjoint_iff_nonempty_inter]
      exact fun hd => hnot (mem_filter.mpr ⟨hC, hd⟩)
    have hinc := subset_treeComponent hc hconn hS₀ hhit
    have hxc : x ∉ C := fun h => notMem_erase x W (hc.1 h)
    have hdeg := h.degree_ge_six_in_tree hJG hS6 hx hxc hinc hc.2.1
    change 6 ≤ N.card at hdeg
    have hothers : P ⊆ insert C T := by
      intro D hD
      by_cases hn : D = C
      · exact mem_insert.mpr (Or.inl hn)
      · have hj := treeComponents_disjoint hC hD (Ne.symm hn)
        exact mem_insert_of_mem (mem_filter.mpr ⟨hD, hj.mono_left hinc⟩)
    have hsize := card_le_card hothers
    rw [card_insert_of_notMem hnot] at hsize
    omega

/-- Lemma 3.2, second assertion, for critical graphs other than K5. -/
lemma Critical4.marginal_ge_five {J : SimpleGraph V} [DecidableRel J.Adj] {S Y : Finset V}
    (h : Critical4 J S) (hJG : J ≤ G) (hSY : S ⊆ Y)
    (hnot : ¬ (S.card = 5 ∧ Clq J S)) {x : V} (hx : x ∈ S)
    (hd : 5 ≤ (nb G (ordinary G Y) x).card) : 5 ≤ marginal G Y x := by
  have hS6 : 6 ≤ S.card := by
    have hh := h.card_ge_five
    by_contra hn
    have he : S.card = 5 := by omega
    exact hnot ⟨he, h.clique_of_card_five he⟩
  rw [marginal_ordinary (h.subset_ordinary hJG hSY hx)]
  have hb := h.tree_count_bound hJG hS6 hSY hx
  omega

/-- Lemma 3.3(3), degrees and releasability in a critical subgraph of a side. -/
lemma State.critical_degrees {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (hG : Host G) {s : State G} (hs : s.Primary) (hJ : Critical4 J S) (hJG : J ≤ G)
    (hS : S ⊆ s.left) {x : V} (hx : x ∈ S) :
    x ∈ ordinary G s.left ∧
    (4 ≤ (nb G (ordinary G s.left) x).card ∧ (nb G (ordinary G s.left) x).card ≤ 5) ∧
    ((nb G (ordinary G s.left) x).card = 5 → s.ReleasableLeft x) ∧
    (nb J S x).card ≤ 5 ∧
    ((nb J S x).card = 5 → s.ReleasableLeft x ∧ nb J S x = nb G s.left x) ∧
    (¬ s.ReleasableLeft x → nb J S x = nb G (ordinary G s.left) x) := by
  have hSO := hJ.subset_ordinary hJG hS
  have hsub : nb J S x ⊆ nb G (ordinary G s.left) x := fun _ hv =>
    mem_nb.mpr ⟨hSO (mem_nb.mp hv).1, hJG (mem_nb.mp hv).2⟩
  have hN := card_le_card hsub
  have hmin := hJ.min_degree hx
  have hnot : ¬ (S.card = 5 ∧ Clq J S) := fun ⟨hn, hcl⟩ =>
    s.freeLeft S hS ⟨fun a ha b hb e => hJG (hcl a ha b hb e), hn⟩
  have hrel : 5 ≤ (nb G (ordinary G s.left) x).card → s.ReleasableLeft x := by
    intro hd
    have hlo := hJ.marginal_ge_five hJG hS hnot hx hd
    have hhi := State.side_marginal_le hs (hS hx)
    unfold State.ReleasableLeft
    omega
  have hdegree : (nb G (ordinary G s.left) x).card ≤ 5 := by
    by_contra hn
    have hp := State.releasable_support hG hs (hS hx) (hrel (by omega))
    rw [← hp.2.1, hp.2.2.1] at hn
    omega
  refine ⟨hSO hx, ⟨by omega, hdegree⟩, fun hd => hrel (by omega), by omega, ?_, ?_⟩
  · intro hd
    have hr := hrel (by omega)
    have hp := State.releasable_support hG hs (hS hx) hr
    exact ⟨hr, (eq_of_subset_of_card_le hsub (by omega)).trans hp.2.1.symm⟩
  · intro hn
    have hlt : (nb G (ordinary G s.left) x).card < 5 := by
      by_contra hh
      exact hn (hrel (by omega))
    exact eq_of_subset_of_card_le hsub (by omega)

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every member of a five-clique is in several four-cliques and is ordinary. -/
lemma Five.subset_ordinary {Y F : Finset V} (hF : Five G F) (hFY : F ⊆ Y) :
    F ⊆ ordinary G Y := by
  intro x hx
  refine mem_sdiff.mpr ⟨hFY hx, fun hn => ?_⟩
  obtain ⟨B, hB, hxB⟩ := mem_covered.mp hn
  have hB4 := (red_packing (G := G) Y).blocks B hB |>.2
  have hFB : ¬ F ⊆ B := fun h => by
    have hh := card_le_card h
    rw [hF.2, hB4] at hh
    omega
  obtain ⟨a, haF, haB⟩ := not_subset.mp hFB
  have hax : a ≠ x := fun e => haB (e.symm ▸ hxB)
  have hsub : {a, x} ⊆ F := by
    intro y hy
    rcases eq_or_of_mem_pair hy with rfl | rfl
    · exact haF
    · exact hx
  obtain ⟨Q, hPQ, hQF, hQ4⟩ := exists_subsuperset_card_eq (n := 4) hsub
    (by rw [card_pair hax]; decide) (by rw [hF.2]; decide)
  have hne : Q ≠ B := fun e => haB (e ▸ hPQ (mem_insert_self _ _))
  exact Finset.disjoint_left.mp (red_isolated hB ⟨hF.1.sub hQF, hQ4⟩ (hQF.trans hFY) hne)
    hxB (hPQ (mem_insert_of_mem (mem_singleton_self _)))

private lemma singleton_packing {Y Q : Finset V} (hq : Pack G Q) (hQY : Q ⊆ Y) :
    Packing G Y {Q} := by
  refine (BK.Packing.mk (?_) (?_) (?_))
  · intro B hb
    rwa [mem_singleton.mp hb]
  · intro B hb
    rwa [mem_singleton.mp hb]
  · intro A ha B hb hne
    exact False.elim (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm))

private lemma unpacked_singleton (Y Q : Finset V) : unpacked Y {Q} = Y \ Q := by
  ext x
  simp [unpacked, mem_covered]

lemma alpha_add_pack {Y Q : Finset V} (hq : Pack G Q) (hQY : Q ⊆ Y) :
    alpha G (Y \ Q) + 7 ≤ alpha G Y ∧
      (alpha G (Y \ Q) + 7 = alpha G Y ↔ Q ∈ red G Y) := by
  have hp := singleton_packing hq hQY
  have hq' : Packing G (unpacked Y {Q}) (red G (Y \ Q)) := by
    rw [unpacked_singleton]
    exact red_packing (Y \ Q)
  have h := hp.union_residual hq'
  rw [unpacked_singleton, red_maximizes, card_singleton] at h
  have hm := packValue_le_alpha h.1
  rw [h.2] at hm
  refine ⟨hm, ⟨fun he => ?_, fun hQ => ?_⟩⟩
  · exact (feasible_of_maximizing h.1 (h.2.trans he)).subset_red (mem_union_left _ (mem_singleton_self _))
  · have hsub : {Q} ⊆ red G Y := singleton_subset_iff.mpr hQ
    have hd := (red_packing (G := G) Y).residual hsub
    have hh := hp.union_residual hd
    have heq : {Q} ∪ (red G Y \ {Q}) = red G Y := by
      apply Subset.antisymm (union_subset hsub sdiff_subset)
      intro B hb
      by_cases h : B ∈ ({Q} : Finset (Finset V))
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hb, h⟩)
    rw [heq, red_maximizes, unpacked_singleton, card_singleton] at hh
    rw [unpacked_singleton] at hd
    exact le_antisymm hm (hh.2 ▸ Nat.add_le_add_right (packValue_le_alpha hd) 7)

private lemma alpha_red_delete {Y : Finset V} {x : V} (hx : x ∈ ordinary G Y) :
    marginal G Y x = marginal G (ordinary G Y) x := by
  have h := (red_sdiff_ordinary (G := G) (singleton_subset_iff.mpr hx)).2
  rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at h
  have he := red_maximizes (G := G) Y
  change edgeCount G (ordinary G Y) + 7 * (red G Y).card = alpha G Y at he
  have ho := alpha_ordinary (G := G) Y
  unfold marginal
  omega

private lemma contact_edges_card {A B : Finset V} (hd : Disjoint A B) :
    (cutEdges G (A ∪ B) A).card = contacts G A B := by
  let E (a : V) := (nb G B a).image (Sym2.mk a)
  have hE : cutEdges G (A ∪ B) A = A.biUnion E := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      constructor
      · intro h
        obtain ⟨hab, ⟨ha, hb⟩, hside⟩ := mem_cutEdges.mp h
        rcases hside with ⟨haA, hbA⟩ | ⟨hbA, haA⟩
        · exact mem_biUnion.mpr ⟨a, haA, mem_image.mpr
            ⟨b, mem_nb.mpr ⟨(mem_union.mp hb).resolve_left hbA, hab⟩, rfl⟩⟩
        · exact mem_biUnion.mpr ⟨b, hbA, mem_image.mpr
            ⟨a, mem_nb.mpr ⟨(mem_union.mp ha).resolve_left haA, hab.symm⟩, Sym2.eq_swap⟩⟩
      · intro h
        obtain ⟨x, hx, hxE⟩ := mem_biUnion.mp h
        obtain ⟨y, hy, he⟩ := mem_image.mp hxE
        change s(x, y) = s(a, b) at he
        rw [← he]
        obtain ⟨hyB, hxy⟩ := mem_nb.mp hy
        exact mem_cutEdges.mpr ⟨hxy, ⟨mem_union_left _ hx, mem_union_right _ hyB⟩,
          Or.inl ⟨hx, fun h => Finset.disjoint_left.mp hd h hyB⟩⟩
  rw [hE, card_biUnion]
  · unfold contacts
    apply sum_congr rfl
    intro a _
    apply card_image_of_injective
    intro x y he
    rcases (Sym2.mk_eq_mk_iff (p := (a, x)) (q := (a, y))).mp he with h | h
    · exact congrArg Prod.snd h
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  · intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    obtain ⟨y, hy, hyb⟩ := mem_image.mp hf
    rcases (Sym2.mk_eq_mk_iff (p := (b, y)) (q := (a, x))).mp hyb with h | h
    · exact hne (congrArg Prod.fst h).symm
    · have he : b = x := congrArg Prod.fst h
      exact Finset.disjoint_left.mp hd hb (he.symm ▸ nb_sub _ _ hx)

private lemma edgeCount_split {A B : Finset V} (hd : Disjoint A B) :
    edgeCount G (A ∪ B) = edgeCount G A + edgeCount G B + contacts G A B := by
  have he : (A ∪ B) \ A = B := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn, fun hb => ⟨Or.inr hb, fun ha =>
      Finset.disjoint_left.mp hd ha hb⟩⟩
  have hsub := union_subset (inducedEdges_mono (G := G) (subset_union_left (s₁ := A) (s₂ := B)))
    (inducedEdges_mono (G := G) (subset_union_right (s₁ := A) (s₂ := B)))
  have hs := card_sdiff_add_card_eq_card hsub
  have hc := contact_edges_card (G := G) hd
  unfold cutEdges at hc
  rw [he] at hc
  have hdis : Disjoint (inducedEdges G A) (inducedEdges G B) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact Finset.disjoint_left.mp hd (mem_inducedEdges.mp he).2.1 (mem_inducedEdges.mp hf).2.1
  rw [hc, card_union_of_disjoint hdis] at hs
  change contacts G A B + (edgeCount G A + edgeCount G B) = edgeCount G (A ∪ B) at hs
  omega

lemma tree_component_red {Y C : Finset V} (hc : TreeComponent G Y C) :
    ∃ P, P ⊆ red G Y ∧ covered P = C := by
  obtain ⟨hCY, ⟨hconn, P, hP, hfull, hcross⟩, hanti⟩ := hc
  have hcov : covered P = C := by
    apply Subset.antisymm hP.covered_subset
    intro x hx
    by_contra hn
    have hh : x ∈ unpacked C P := mem_sdiff.mpr ⟨hx, hn⟩
    rw [hfull] at hh
    exact notMem_empty _ hh
  refine ⟨P, Feasible.subset_red ⟨hP.mono_set hCY, ?_⟩, hcov⟩
  intro S hS
  let T := P \ S
  have hTP : T ⊆ P := sdiff_subset
  have hT : Packing G (covered T) T :=
    (BK.Packing.mk ((hP.sub hTP).blocks) (fun B hB _ hv => mem_covered.mpr ⟨B, hB, hv⟩) ((hP.sub hTP).disjoint))
  have hTC : covered T ⊆ C := fun _ hx => hcov ▸ covered_mono hTP hx
  have hCT : C \ covered S = covered T := by
    ext x
    constructor
    · intro hx
      obtain ⟨hC, hSx⟩ := mem_sdiff.mp hx
      obtain ⟨B, hB, hxB⟩ := mem_covered.mp (hcov.symm ▸ hC)
      exact mem_covered.mpr ⟨B, mem_sdiff.mpr ⟨hB, fun hBS => hSx (mem_covered.mpr ⟨B, hBS, hxB⟩)⟩, hxB⟩
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_covered.mp hx
      refine mem_sdiff.mpr ⟨hTC hx, fun hSx => ?_⟩
      obtain ⟨A, ha, hxA⟩ := mem_covered.mp hSx
      exact Finset.disjoint_left.mp (hP.disjoint B (hTP hB) A (hS ha)
        (fun e => (mem_sdiff.mp hB).2 (e.symm ▸ ha))) hxB hxA
  have hYS : unpacked Y S = covered T ∪ (Y \ C) := by
    rw [← hCT]
    ext x
    simp only [unpacked, mem_union, mem_sdiff]
    have h1 : x ∈ C → x ∈ Y := fun h => hCY h
    have h2 : x ∈ covered S → x ∈ C := fun h => hcov ▸ covered_mono hS h
    tauto
  have hcut : Disjoint (covered T) (Y \ C) :=
    Finset.disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (hTC ha)
  have hE : edgeCount G (covered T) ≤ 7 * T.card := by
    rcases T.eq_empty_or_nonempty with he | hn
    · simp [he, covered, edgeCount, inducedEdges]
    have hb := crossEdges_subtree_bound hconn hP hfull hcross hTP hn
    have hs : packingCrossEdges G (covered T) T ⊆
        packingCrossEdges G C P ∩ inducedEdges G (covered T) := by
      intro e he
      obtain ⟨heT, hn⟩ := mem_sdiff.mp he
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨inducedEdges_mono hTC heT, ?_⟩, heT⟩
      intro h
      rcases mem_union.mp h with h | h
      · rw [hfull] at h
        induction e using Sym2.inductionOn with
        | _ a b => exact notMem_empty _ (mem_inducedEdges.mp h).2.1
      · obtain ⟨B, hb, he⟩ := mem_biUnion.mp h
        by_cases hBT : B ∈ T
        · exact hn (mem_union_right _ (mem_biUnion.mpr ⟨B, hBT, he⟩))
        · induction e using Sym2.inductionOn with
          | _ a b =>
            obtain ⟨A, ha, haA⟩ := mem_covered.mp (mem_inducedEdges.mp heT).2.1
            exact Finset.disjoint_left.mp (hP.disjoint A (hTP ha) B hb (fun e => hBT (e ▸ ha)))
              haA (mem_inducedEdges.mp he).2.1
    have hle := (card_le_card hs)
    have hbal := packing_value_balance hT
    unfold packValue at hbal
    have he : unpacked (covered T) T = ∅ := by simp [unpacked]
    rw [he, show edgeCount G ∅ = 0 by simp [edgeCount, inducedEdges]] at hbal
    omega
  unfold packValue
  rw [hYS, edgeCount_union_of_anticomplete hcut (hanti.mono hTC Subset.rfl)]
  change _ ≤ edgeCount G (Y \ covered P) + _
  rw [hcov]
  have hsize := card_sdiff_add_card_eq_card hS
  change T.card + S.card = P.card at hsize
  omega

private lemma tree_contacts {Y Z R : Finset V} (hZ : Z ⊆ ordinary G Y)
    (hR : R ⊆ ordinary G Y \ Z)
    (hcontain : ∀ C ∈ treeComponents G (ordinary G Y \ Z), C ⊆ R) :
    2 * treeCount G (ordinary G Y \ Z) ≤ contacts G Z R := by
  let W := ordinary G Y
  let P := treeComponents G (W \ Z)
  let E (C : Finset V) := cutEdges G W C
  have hshore : Disjoint Z R := Finset.disjoint_left.mpr fun _ hz hr =>
    (mem_sdiff.mp (hR hr)).2 hz
  have hf : ∀ C ∈ P, ∀ a b : V, s(a, b) ∈ E C →
      G.Adj a b ∧ ((a ∈ C ∧ b ∈ Z) ∨ (b ∈ C ∧ a ∈ Z)) := by
    intro C hC a b hs
    have hc := mem_treeComponents.mp hC
    obtain ⟨hab, ⟨ha, hb⟩, he⟩ := mem_cutEdges.mp hs
    refine ⟨hab, ?_⟩
    rcases he with ⟨haC, hbC⟩ | ⟨hbC, haC⟩
    · exact Or.inl ⟨haC, by
        by_contra hn
        exact hc.2.2 a haC b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hb, hn⟩, hbC⟩) hab⟩
    · exact Or.inr ⟨hbC, by
        by_contra hn
        exact hc.2.2 b hbC a (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha, hn⟩, haC⟩) hab.symm⟩
  have hdis : (P : Set (Finset V)).PairwiseDisjoint E := by
    intro C hC D hD hCD
    apply Finset.disjoint_left.mpr
    intro e he hf'
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hd := treeComponents_disjoint hC hD hCD
      have hC' := (hf C hC a b he).2
      have hD' := (hf D hD a b hf').2
      rcases hC' with ⟨haC, hbZ⟩ | ⟨hbC, haZ⟩ <;>
        rcases hD' with ⟨haD, hbZ'⟩ | ⟨hbD, haZ'⟩
      · exact Finset.disjoint_left.mp hd haC haD
      · exact Finset.disjoint_left.mp hshore haZ' (hcontain C hC haC)
      · exact Finset.disjoint_left.mp hshore haZ (hcontain D hD haD)
      · exact Finset.disjoint_left.mp hd hbC hbD
  have hsub : P.biUnion E ⊆ cutEdges G (Z ∪ R) Z := by
    intro e he
    obtain ⟨C, hc, he⟩ := mem_biUnion.mp he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, h⟩ := hf C hc a b he
      rcases h with ⟨haC, hbZ⟩ | ⟨hbC, haZ⟩
      · have haR := hcontain C hc haC
        exact mem_cutEdges.mpr ⟨hab, ⟨mem_union_right _ haR, mem_union_left _ hbZ⟩,
          Or.inr ⟨hbZ, fun h => Finset.disjoint_left.mp hshore h haR⟩⟩
      · have hbR := hcontain C hc hbC
        exact mem_cutEdges.mpr ⟨hab, ⟨mem_union_left _ haZ, mem_union_right _ hbR⟩,
          Or.inl ⟨haZ, fun h => Finset.disjoint_left.mp hshore h hbR⟩⟩
  have hbound := card_le_card hsub
  rw [card_biUnion hdis, contact_edges_card hshore] at hbound
  have h2 : ∀ C ∈ P, 2 ≤ (E C).card := fun C hC =>
    ordinary_tree_boundary ((mem_treeComponents.mp hC).1.trans sdiff_subset)
      (mem_treeComponents.mp hC).2.1
  have h := sum_le_sum h2
  rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm P.card] at h
  exact h.trans hbound

/-- The common upper bound in (5), with equality precisely for a red residual pack. -/
lemma Five.marginal_upper {D F : Finset V} (hF : Five G F) (hFD : F ⊆ D)
    {w : V} (hw : w ∈ F) :
    let W := ordinary G D
    let U := W \ F
    let H := (alpha G W : ℤ) - 7 - alpha G U
    marginal G D w ≤ H ∧ (marginal G D w = H ↔ F.erase w ∈ red G (D.erase w)) := by
  let W := ordinary G D
  let U := W \ F
  have hFW := hF.subset_ordinary hFD
  have hwW := hFW hw
  let Q := F.erase w
  have hQ : Pack G Q := ⟨hF.1.sub (erase_subset _ _), by
    dsimp [Q]; rw [card_erase_of_mem hw, hF.2]⟩
  have hQW : Q ⊆ W.erase w := fun _ h => mem_erase.mpr
    ⟨(mem_erase.mp h).1, hFW (mem_of_mem_erase h)⟩
  have he : W.erase w \ Q = U := by
    ext v
    simp only [Q, U, mem_sdiff, mem_erase]
    have h : v = w → v ∈ F := fun e => e.symm ▸ hw
    tauto
  have h := alpha_add_pack hQ hQW
  rw [he] at h
  have hR := (red_sdiff_ordinary (G := G) (singleton_subset_iff.mpr hwW)).1
  rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase] at hR
  have hred : Q ∈ red G (D.erase w) ↔ Q ∈ red G (W.erase w) := by
    rw [hR, mem_union]
    have hn : Q ∉ red G D := by
      intro hq
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Q.card by rw [hQ.2]; decide)
      exact (mem_sdiff.mp (hFW (mem_of_mem_erase hx))).2 (mem_covered.mpr ⟨Q, hq, hx⟩)
    tauto
  change marginal G D w ≤ _ ∧ (marginal G D w = _ ↔ Q ∈ red G (D.erase w))
  rw [alpha_red_delete hwW, hred, ← h.2]
  change (alpha G W : ℤ) - alpha G (W.erase w) ≤ alpha G W - 7 - alpha G U ∧
    ((alpha G W : ℤ) - alpha G (W.erase w) = alpha G W - 7 - alpha G U ↔
      alpha G U + 7 = alpha G (W.erase w))
  constructor
  · have hh := h.1
    omega
  · constructor <;> intro he <;> omega

/-- The bound H equals 3 plus the cross-edge count minus the number of tree components. -/
lemma Five.exchange_height {D F : Finset V} (hF : Five G F) (hFD : F ⊆ D) :
    let W := ordinary G D
    let U := W \ F
    (alpha G W : ℤ) - 7 - alpha G U = 3 + (contacts G F U : ℤ) - treeCount G U ∧
      2 * treeCount G U ≤ contacts G F U := by
  let W := ordinary G D
  let U := W \ F
  have hFW := hF.subset_ordinary hFD
  have hu : F ∪ U = W := by
    apply Subset.antisymm (union_subset hFW sdiff_subset)
    intro x hx
    by_cases hf : x ∈ F
    · exact mem_union_left _ hf
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx, hf⟩)
  have hd : Disjoint F U := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have h := edgeCount_split (G := G) hd
  rw [hu, edgeCount_clique hF.1, hF.2] at h
  have hα := alpha_ordinary (G := G) D
  change alpha G W = edgeCount G W at hα
  change (alpha G W : ℤ) - 7 - alpha G U = 3 + (contacts G F U : ℤ) - treeCount G U ∧
    2 * treeCount G U ≤ contacts G F U
  rw [hα, alpha_eq_edges_add_trees (G := G) U]
  refine ⟨?_, tree_contacts hFW Subset.rfl (fun C hC => (mem_treeComponents.mp hC).1)⟩
  rw [show (5 : ℕ).choose 2 = 10 by decide] at h
  omega

/-- The lower bound in (5) when the residual pack is not red. -/
lemma Five.marginal_lower_not_red {D F : Finset V} (hF : Five G F) (hFD : F ⊆ D)
    {w : V} (hw : w ∈ F) (hn : F.erase w ∉ red G (D.erase w)) :
    8 + ((nb G (ordinary G D \ F) w).card : ℤ) ≤ 2 * marginal G D w := by
  let W := ordinary G D
  let U := W \ F
  let Q := F.erase w
  have hFW := hF.subset_ordinary hFD
  have hwW := hFW hw
  have hQ : Pack G Q := ⟨hF.1.sub (erase_subset _ _), by dsimp [Q]; rw [card_erase_of_mem hw, hF.2]⟩
  have hQW : Q ⊆ W.erase w := fun _ h => mem_erase.mpr
    ⟨(mem_erase.mp h).1, hFW (mem_of_mem_erase h)⟩
  have hred : red G (D.erase w) = red G D ∪ red G (W.erase w) := by
    simpa only [sdiff_singleton_eq_erase] using (red_sdiff_ordinary (G := G) (singleton_subset_iff.mpr hwW)).1
  have hCU : ∀ C ∈ treeComponents G (W \ {w}), C ⊆ U := by
    intro C hC
    have hCt := mem_treeComponents.mp hC
    have he : W \ {w} = W.erase w := sdiff_singleton_eq_erase _ _
    rw [he] at hCt
    obtain ⟨P, hP, hcov⟩ := tree_component_red hCt
    intro x hx
    have hxW := mem_of_mem_erase (hCt.1 hx)
    refine mem_sdiff.mpr ⟨hxW, fun hxF => ?_⟩
    obtain ⟨B, hB, hxB⟩ := mem_covered.mp (hcov.symm ▸ hx)
    have hxQ : x ∈ Q := mem_erase.mpr ⟨(mem_erase.mp (hCt.1 hx)).1, hxF⟩
    have hneq : Q ≠ B := fun e => by
      apply hn
      rw [hred]
      exact mem_union_right _ (show Q ∈ red G (W.erase w) from e.symm ▸ hP hB)
    exact Finset.disjoint_left.mp (red_isolated (hP hB) hQ hQW hneq) hxB hxQ
  have hU : U ⊆ W \ {w} := fun v hv => mem_sdiff.mpr
    ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (mem_singleton.mp h ▸ hw)⟩
  have hb := tree_contacts (singleton_subset_iff.mpr hwW) hU hCU
  change 2 * treeCount G (W \ {w}) ≤ ∑ a ∈ ({w} : Finset V), (nb G U a).card at hb
  rw [sum_singleton, sdiff_singleton_eq_erase] at hb
  have hs := nb_split (G := G) F W hFW w
  rw [nb_clq_card hF.1 hw, hF.2] at hs
  change (nb G W w).card = 5 - 1 + (nb G U w).card at hs
  rw [marginal_ordinary hwW]
  change 8 + ((nb G U w).card : ℤ) ≤ 2 * (((nb G W w).card : ℤ) - treeCount G (W.erase w))
  omega

private def height (D F : Finset V) : ℤ :=
  (alpha G (ordinary G D) : ℤ) - 7 - alpha G (ordinary G D \ F)

private lemma Five.low_height {D F : Finset V} (hF : Five G F) (hFD : F ⊆ D)
    (hH : height (G := G) D F ≤ 4) {w : V} (hw : w ∈ F) :
    marginal G D w = height (G := G) D F ∧ F.erase w ∈ red G (D.erase w) := by
  have h := hF.marginal_upper hFD hw
  change marginal G D w ≤ height (G := G) D F ∧ _ at h
  by_cases hr : F.erase w ∈ red G (D.erase w)
  · exact ⟨h.2.mpr hr, hr⟩
  · have hl := hF.marginal_lower_not_red hFD hw hr
    have he : marginal G D w = height (G := G) D F := by omega
    exact False.elim (hr (h.2.mp he))

private lemma Five.high_height {D F : Finset V} (hF : Five G F) (hFD : F ⊆ D)
    (hH : 4 < height (G := G) D F) {w : V} (hw : w ∈ F)
    (hk : 0 < (nb G (ordinary G D \ F) w).card) : 5 ≤ marginal G D w := by
  have h := hF.marginal_upper hFD hw
  change _ ∧ (marginal G D w = height (G := G) D F ↔ _) at h
  by_cases hr : F.erase w ∈ red G (D.erase w)
  · have he := h.2.mpr hr
    omega
  · have hl := hF.marginal_lower_not_red hFD hw hr
    omega

namespace State

def AlternativeLeft (s : State G) (v w : V) : Prop := w ≠ v ∧ s.MovableLeft v w

lemma swap_vacancy {s : State G} {v w : V} (hv : v ∈ s.vacancies) (hw : w ∈ s.left)
    (hn : w ≠ v) (hf : FiveFree G ((insert v s.left).erase w)) :
    ∃ t : State G, t.left = (insert v s.left).erase w ∧ t.right = s.right ∧
      t.vacancies = insert w (s.vacancies.erase v) := by
  have hi : v ∈ (s.vacateLeft hw).vacancies := mem_insert_of_mem hv
  have he : insert v (s.left.erase w) = (insert v s.left).erase w := by
    ext x
    simp only [mem_insert, mem_erase]
    have h : x = v → x ≠ w := fun e => e.symm ▸ hn.symm
    tauto
  have ho : (s.vacateLeft hw).OpenLeft v := by
    change FiveFree G (insert v (s.left.erase w))
    rwa [he]
  refine ⟨(s.vacateLeft hw).fillLeft hi ho, he, rfl, ?_⟩
  ext x
  change x ∈ (insert w s.vacancies).erase v ↔ x ∈ insert w (s.vacancies.erase v)
  simp only [mem_insert, mem_erase]
  have h : x = w → x ≠ v := fun e => e.symm ▸ hn
  tauto

lemma deletion_bound {s : State G} (hs : s.Primary) {v w : V} (hv : v ∈ s.vacancies)
    (hw : w ∈ insert v s.left) (hf : FiveFree G ((insert v s.left).erase w)) :
    marginal G (insert v s.left) w ≤ marginal G (insert v s.left) v := by
  by_cases h : w = v
  · rw [h]
  have hwL := (mem_insert.mp hw).resolve_left h
  obtain ⟨t, htL, htR, htV⟩ := swap_vacancy hv hwL h hf
  have hn : v ∉ s.left := fun h => Finset.disjoint_left.mp s.sepLeft h hv
  have hwV : w ∉ s.vacancies.erase v := fun hv' => Finset.disjoint_left.mp s.sepLeft hwL (mem_of_mem_erase hv')
  have hcard : t.vacancies.card = s.vacancies.card := by
    rw [htV, card_insert_of_notMem hwV, card_erase_of_mem hv]
    have := card_pos.mpr ⟨v, hv⟩
    omega
  have hval := hs t
  unfold value at hval
  rw [htL, htR, hcard] at hval
  unfold marginal
  rw [erase_insert hn]
  omega

private lemma completion_contains_v {s : State G} {v : V} {F : Finset V}
    (hF : Five G F) (hFD : F ⊆ insert v s.left) : v ∈ F := by
  by_contra hn
  exact s.freeLeft F (fun x hx => (mem_insert.mp (hFD hx)).resolve_left fun e => hn (e ▸ hx)) hF

private lemma completion_neighbors {s : State G} {v : V} {F : Finset V}
    (hF : Five G F) (hFD : F ⊆ insert v s.left) : F.erase v ⊆ nb G s.left v := by
  intro x hx
  obtain ⟨hne, hxF⟩ := mem_erase.mp hx
  exact mem_nb.mpr ⟨(mem_insert.mp (hFD hxF)).resolve_left hne,
    hF.1 v (completion_contains_v hF hFD) x hxF hne.symm⟩

private lemma completion_v_marginal {s : State G} {v : V} :
    marginal G (insert v s.left) v ≤ max 4 ((nb G s.left v).card : ℤ) := by
  have h := marginal_le_max_degree (G := G) (mem_insert_self v s.left)
  have he : nb G (insert v s.left) v = nb G s.left v := by
    ext x
    simp only [mem_nb, mem_insert]
    exact ⟨fun ⟨hx, ha⟩ => ⟨hx.resolve_left ha.ne.symm, ha⟩, fun ⟨hx, ha⟩ => ⟨Or.inr hx, ha⟩⟩
  rwa [he] at h

private lemma completion_v_degree {s : State G} (hG : Host G) (hs : s.Primary) {v : V}
    (hv : v ∈ s.vacancies) : (nb G s.left v).card ≤ 5 := by
  have hright := (vacancy_contacts_right hs hv).1
  have h := card_le_card (union_subset
    (nb_mono (G := G) (subset_univ s.left) v)
    (nb_mono (G := G) (subset_univ s.right) v))
  rw [card_union_of_disjoint (s.sepSides.mono (nb_sub _ _) (nb_sub _ _))] at h
  have h9 := hG.deg v
  dsimp only [State.left, State.right] at *
  omega

lemma admissible_unique {s : State G} {v w : V} {F : Finset V}
    (hw : w ∈ F) (hu : ∀ K ⊆ insert v s.left, Five G K → K = F) :
    FiveFree G ((insert v s.left).erase w) := by
  intro K hK hfive
  have he := hu K (hK.trans (erase_subset _ _)) hfive
  exact notMem_erase w _ (hK (he.symm ▸ hw))

private lemma unique_high_height {s : State G} (hG : Host G) (hs : s.Primary)
    {v : V} (hv : v ∈ s.vacancies) {F : Finset V} (hF : Five G F) (hFD : F ⊆ insert v s.left)
    (hu : ∀ K ⊆ insert v s.left, Five G K → K = F)
    (hh : 4 < height (G := G) (insert v s.left) F) :
    marginal G (insert v s.left) v = 5 ∧ ∃ w ∈ F, s.AlternativeLeft v w := by
  let D := insert v s.left
  let W := ordinary G D
  let U := W \ F
  have hvF := completion_contains_v hF hFD
  have hFW := hF.subset_ordinary hFD
  have hc := (hF.exchange_height hFD).1
  change height (G := G) D F = 3 + (contacts G F U : ℤ) - treeCount G U at hc
  change 4 < height (G := G) D F at hh
  have hK : 2 ≤ contacts G F U := by omega
  have hkv : (nb G U v).card ≤ 1 := by
    have hh := nb_split (G := G) F W hFW v
    rw [nb_clq_card hF.1 hvF, hF.2] at hh
    have h1 := card_le_card (nb_mono (G := G) (show W ⊆ D from sdiff_subset) v)
    have hnb : nb G D v = nb G s.left v := by
      ext x
      simp only [D, mem_nb, mem_insert]
      exact ⟨fun ⟨hx, ha⟩ => ⟨hx.resolve_left ha.ne.symm, ha⟩, fun ⟨hx, ha⟩ => ⟨Or.inr hx, ha⟩⟩
    rw [hnb] at h1
    have h5 := completion_v_degree hG hs hv
    change (nb G W v).card = 5 - 1 + (nb G U v).card at hh
    omega
  obtain ⟨w, hw, hn, hk⟩ : ∃ w ∈ F, w ≠ v ∧ 0 < (nb G U w).card := by
    by_contra hn
    push Not at hn
    have hzero : ∑ a ∈ F.erase v, (nb G U a).card = 0 := sum_eq_zero (fun a ha =>
      by have := hn a (mem_of_mem_erase ha) (mem_erase.mp ha).1; omega)
    have hsum := sum_erase_add (f := fun a => (nb G U a).card) (s := F) hvF
    change _ + _ = contacts G F U at hsum
    omega
  have hlo := hF.high_height hFD hh hw hk
  have hadm := admissible_unique hw hu
  have hle := deletion_bound hs hv (hFD hw) hadm
  have hvle := completion_v_marginal (G := G) (s := s) (v := v)
  have hv5 := completion_v_degree hG hs hv
  refine ⟨by omega, ⟨w, hw, hn, hadm, by omega⟩⟩

lemma l34_four {s : State G} (hG : Host G) (hs : s.Primary) {v : V} (hv : v ∈ s.vacancies)
    {F : Finset V} (hF : Five G F) (hFD : F ⊆ insert v s.left) (hd : (nb G s.left v).card = 4) :
    (∀ w ∈ F, w ≠ v → s.AlternativeLeft v w) ∧ F.erase v ∈ red G s.left ∧
    ∀ Q ⊆ s.left, Pack G Q → Q ≠ F.erase v → Disjoint (F.erase v) Q := by
  have hvF := completion_contains_v hF hFD
  have hu : ∀ K ⊆ insert v s.left, Five G K → K = F := by
    intro K hKD hK
    have hvK := completion_contains_v hK hKD
    have hk := completion_neighbors hK hKD
    have hf := completion_neighbors hF hFD
    have hKe := eq_of_subset_of_card_le hk (by rw [card_erase_of_mem hvK, hK.2, hd])
    have hFe := eq_of_subset_of_card_le hf (by rw [card_erase_of_mem hvF, hF.2, hd])
    rw [← insert_erase hvK, ← insert_erase hvF, hKe, hFe]
  have hl : height (G := G) (insert v s.left) F ≤ 4 := by
    by_contra hn
    have h5 := (unique_high_height hG hs hv hF hFD hu (by omega)).1
    have hm := completion_v_marginal (G := G) (s := s) (v := v)
    rw [hd] at hm
    omega
  have hrv := hF.low_height hFD hl hvF
  have he : (insert v s.left).erase v = s.left :=
    erase_insert (fun h => Finset.disjoint_left.mp s.sepLeft h hv)
  have hr : F.erase v ∈ red G s.left := he ▸ hrv.2
  refine ⟨fun w hw hn => ⟨hn, admissible_unique hw hu, ?_⟩, hr, ?_⟩
  · rw [(hF.low_height hFD hl hw).1, hrv.1]
  · intro Q hQ hP hn
    exact red_isolated hr hP hQ hn

end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma Five.erase_pack {F : Finset V} (hF : Five G F) {v : V} (hv : v ∈ F) :
    Pack G (F.erase v) :=
  ⟨hF.1.sub (erase_subset _ _), by rw [card_erase_of_mem hv, hF.2]⟩

private lemma Pack.extend {Q : Finset V} (hQ : Pack G Q) {v : V} (hv : v ∉ Q)
    (ha : ∀ x ∈ Q, G.Adj v x) : Five G (insert v Q) :=
  ⟨hQ.1.insert (fun x hx _ => ha x hx), by rw [card_insert_of_notMem hv, hQ.2]⟩

namespace State

private lemma vacancy_not_left {s : State G} {v : V} (hv : v ∈ s.vacancies) : v ∉ s.left :=
  fun h => Finset.disjoint_left.mp s.sepLeft h hv

private lemma completion_contains {s : State G} {v : V} {F : Finset V}
    (hF : Five G F) (hFD : F ⊆ insert v s.left) : v ∈ F := by
  by_contra hv
  exact s.freeLeft F (fun x hx => (mem_insert.mp (hFD hx)).resolve_left
    (fun e => hv (e ▸ hx))) hF

private lemma completion_erase_subset {s : State G} {v : V} {F : Finset V}
    (hFD : F ⊆ insert v s.left) : F.erase v ⊆ s.left :=
  fun _ hx => (mem_insert.mp (hFD (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1

private lemma contacts_le {s : State G} (hG : Host G) (v : V) :
    (nb G s.left v).card + (nb G s.right v).card ≤ 9 := by
  have hd := s.sepSides.mono (nb_sub (G := G) s.left v) (nb_sub (G := G) s.right v)
  rw [← card_union_of_disjoint hd]
  exact (card_le_card (union_subset (nb_mono (subset_univ _) _) (nb_mono (subset_univ _) _))).trans
    (hG.deg v)

private lemma opposite_block {s : State G} (hG : Host G) (hs : s.Primary)
    {v : V} (hv : v ∈ s.vacancies) (hl : 5 ≤ (nb G s.left v).card) :
    (nb G s.right v).card = 4 ∧ Pack G (nb G s.right v) ∧ nb G s.right v ∈ red G s.right := by
  have hr := vacancy_contacts_right hs hv
  have hb := contacts_le hG v (s := s)
  have he : (nb G s.right v).card = 4 := by omega
  have hp : Pack G (nb G s.right v) := ⟨hr.2 he, he⟩
  have hn : v ∉ s.right := fun hx => Finset.disjoint_left.mp s.sepRight hx hv
  have hf := hp.extend (fun hx => hn (nb_sub _ _ hx)) (fun x hx => (mem_nb.mp hx).2)
  have red := (l34_four hG (primary_swap hs) hv hf (insert_subset_insert v (nb_sub _ _)) he).2.1
  rw [erase_insert (fun hx => hn (nb_sub _ _ hx))] at red
  exact ⟨he, hp, red⟩

lemma ExchangeLeft.exists_of_alternative {s : State G} {v w : V} (hv : v ∈ s.vacancies)
    (hw : w ∈ s.left) (hm : s.AlternativeLeft v w) : ∃ t, s.ExchangeLeft t v w := by
  obtain ⟨t, hl, hr, hV⟩ := swap_vacancy hv hw hm.1 hm.2.1
  exact ⟨t, BK.State.ExchangeLeft.mk hv hw hm.2 hl hr hV⟩

lemma ExchangeLeft.new_vacant {s t : State G} {v w : V} (h : s.ExchangeLeft t v w) :
    w ∈ t.vacancies := h.vacancies_eq.symm ▸ mem_insert_self _ _

lemma ExchangeLeft.primary {s t : State G} {v w : V} (h : s.ExchangeLeft t v w) (hs : s.Primary) :
    t.Primary := by
  have hcard : t.vacancies.card = s.vacancies.card := by
    have hn : w ∉ s.vacancies.erase v := fun h' =>
      Finset.disjoint_left.mp s.sepLeft h.occupied (mem_of_mem_erase h')
    rw [h.vacancies_eq, card_insert_of_notMem hn, card_erase_of_mem h.vacant]
    have := card_pos.mpr ⟨v, h.vacant⟩
    omega
  have hm := h.movable.2
  unfold marginal at hm
  rw [erase_insert (vacancy_not_left h.vacant)] at hm
  intro u
  apply le_trans _ (hs u)
  unfold value
  rw [h.left_eq, h.right_eq, hcard]
  omega

end State

end

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

namespace PairSeparation

variable {S E D : Finset V} {u v : V}

private def withPair (u v : V) (A : Finset V) : Finset V := insert u (insert v A)

private lemma mem_of_split {x : V} (h : PairSeparation J S u v E D) (hx : x ∈ E ∪ D) :
    x ∈ S ∧ x ≠ u ∧ x ≠ v := by
  rw [(BK.PairSeparation.split h), mem_erase, mem_erase] at hx
  tauto

private lemma symm (h : PairSeparation J S u v E D) : PairSeparation J S u v D E :=
  (BK.PairSeparation.mk ((BK.PairSeparation.ne h)) ((BK.PairSeparation.hu h)) ((BK.PairSeparation.hv h)) ((BK.PairSeparation.right_ne h)) ((BK.PairSeparation.left_ne h)) (by rw [union_comm, (BK.PairSeparation.split h)]) ((BK.PairSeparation.disjoint h).symm) ((BK.PairSeparation.noCross h).symm))

private lemma withPair_subset (h : PairSeparation J S u v E D) : withPair u v E ⊆ S :=
  insert_subset (BK.PairSeparation.hu h) (insert_subset (BK.PairSeparation.hv h) (fun _ hx => (h.mem_of_split (mem_union_left _ hx)).1))

private lemma withPair_ne (h : PairSeparation J S u v E D) : withPair u v E ≠ S := by
  obtain ⟨x, hx⟩ := (BK.PairSeparation.right_ne h)
  have hxs := h.mem_of_split (mem_union_right _ hx)
  intro e
  have hm : x ∈ withPair u v E := e.symm ▸ hxs.1
  exact Finset.disjoint_left.mp (BK.PairSeparation.disjoint h)
    ((mem_insert.mp ((mem_insert.mp hm).resolve_left hxs.2.1)).resolve_left hxs.2.2) hx

private lemma pair_color_permutation {a b c d : Fin 4} (h : a = b ↔ c = d) :
    ∃ p : Equiv.Perm (Fin 4), p a = c ∧ p b = d := by
  by_cases ha : a = b
  · exact ⟨Equiv.swap a c, Equiv.swap_apply_left _ _, ha ▸ (h.mp ha ▸ Equiv.swap_apply_left a c)⟩
  · let p := Equiv.swap a c
    have hpa : p a = c := Equiv.swap_apply_left _ _
    have hpbc : c ≠ p b := fun e => ha (p.injective (hpa.trans e))
    have hc : c ≠ d := fun e => ha (h.mpr e)
    refine ⟨p.trans (Equiv.swap (p b) d), ?_, Equiv.swap_apply_left _ _⟩
    change Equiv.swap (p b) d (p a) = c
    rw [hpa, Equiv.swap_apply_of_ne_of_ne hpbc hc]

private lemma glue (h : PairSeparation J S u v E D)
    {c d : V → Fin 4} (hc : PC J (withPair u v E) c) (hd : PC J (withPair u v D) d)
    (he : c u = c v ↔ d u = d v) : ∃ color : V → Fin 4, PC J S color := by
  obtain ⟨p, hpu, hpv⟩ := pair_color_permutation he.symm
  let e : V → Fin 4 := fun x => if x ∈ D then p (d x) else c x
  have hl : ∀ x ∈ withPair u v E, e x = c x := by
    intro x hx
    have hn : x ∉ D := by
      intro hxd
      have hne := (h.mem_of_split (mem_union_right _ hxd)).2
      exact Finset.disjoint_left.mp (BK.PairSeparation.disjoint h)
        ((mem_insert.mp ((mem_insert.mp hx).resolve_left hne.1)).resolve_left hne.2) hxd
    simp [e, hn]
  have hr : ∀ x ∈ withPair u v D, e x = p (d x) := by
    intro x hx
    rcases mem_insert.mp hx with hxu | hx
    · subst x
      have hn : u ∉ D := fun hu => (h.mem_of_split (mem_union_right _ hu)).2.1 rfl
      simp [e, hn, hpu]
    · rcases mem_insert.mp hx with hxv | hx
      · subst x
        have hn : v ∉ D := fun hv => (h.mem_of_split (mem_union_right _ hv)).2.2 rfl
        simp [e, hn, hpv]
      · simp [e, hx]
  have edgeOn : ∀ x ∈ S, ∀ y ∈ S, J.Adj x y →
      (x ∈ withPair u v E ∧ y ∈ withPair u v E) ∨
      (x ∈ withPair u v D ∧ y ∈ withPair u v D) := by
    have memSide : ∀ x ∈ S, x = u ∨ x = v ∨ x ∈ E ∨ x ∈ D := by
      intro x hx
      by_cases hu : x = u
      · exact Or.inl hu
      · by_cases hv : x = v
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr (mem_union.mp ((BK.PairSeparation.split h).symm ▸ mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, hx⟩⟩)))
    intro x hx y hy haj
    have hp {x : V} (hx : x = u ∨ x = v) (A : Finset V) : x ∈ withPair u v A :=
      mem_insert.mpr (hx.imp id fun h => mem_insert.mpr (Or.inl h))
    have hmem {x : V} {A : Finset V} (hx : x ∈ A) : x ∈ withPair u v A :=
      mem_insert_of_mem (mem_insert_of_mem hx)
    have hm (x : V) (hx : x ∈ S) : (x = u ∨ x = v) ∨ x ∈ E ∨ x ∈ D :=
      (memSide x hx).elim (fun h => Or.inl (Or.inl h))
        (fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
    rcases hm x hx with hxp | hxe | hxd
    · rcases hm y hy with hyp | hye | hyd
      · exact Or.inl ⟨hp hxp E, hp hyp E⟩
      · exact Or.inl ⟨hp hxp E, hmem hye⟩
      · exact Or.inr ⟨hp hxp D, hmem hyd⟩
    · rcases hm y hy with hyp | hye | hyd
      · exact Or.inl ⟨hmem hxe, hp hyp E⟩
      · exact Or.inl ⟨hmem hxe, hmem hye⟩
      · exact False.elim ((BK.PairSeparation.noCross h) x hxe y hyd haj)
    · rcases hm y hy with hyp | hye | hyd
      · exact Or.inr ⟨hmem hxd, hp hyp D⟩
      · exact False.elim ((BK.PairSeparation.noCross h) y hye x hxd haj.symm)
      · exact Or.inr ⟨hmem hxd, hmem hyd⟩

  refine ⟨e, fun x hx y hy hxy => ?_⟩
  rcases edgeOn x hx y hy hxy with ⟨hxl, hyl⟩ | ⟨hxr, hyr⟩
  · rw [hl x hxl, hl y hyl]
    exact hc x hxl y hyl hxy
  · rw [hr x hxr, hr y hyr]
    exact fun he => hd x hxr y hyr hxy (p.injective he)

private lemma side_colors (h : PairSeparation J S u v E D) (hJ : Critical4 J S) :
    ∃ c : V → Fin 4, PC J (withPair u v E) c :=
  hJ.vertexMinimal _ h.withPair_subset h.withPair_ne

/-- The coloring relations on the two sides of a separating pair in Lemma 3.10. -/
lemma l310_relations (h : PairSeparation J S u v E D) (hJ : Critical4 J S) :
    ¬ J.Adj u v ∧
    ((∀ c : V → Fin 4, PC J (withPair u v E) c → c u = c v) ∧
      (∀ c : V → Fin 4, PC J (withPair u v D) c → c u ≠ c v) ∨
     (∀ c : V → Fin 4, PC J (withPair u v D) c → c u = c v) ∧
      (∀ c : V → Fin 4, PC J (withPair u v E) c → c u ≠ c v)) := by
  have hn : ∀ c d : V → Fin 4, PC J (withPair u v E) c → PC J (withPair u v D) d →
      ¬ (c u = c v ↔ d u = d v) := by
    intro c d hc hd he
    obtain ⟨e, he⟩ := h.glue hc hd he
    exact hJ.noColor e he
  obtain ⟨c, hc⟩ := h.side_colors hJ
  obtain ⟨d, hd⟩ := h.symm.side_colors hJ
  have huv (f : V → Fin 4) {A : Finset V} (hf : PC J (withPair u v A) f) (he : f u = f v) :
      ¬ J.Adj u v :=
    fun haj => hf u (mem_insert_self _ _) v (mem_insert_of_mem (mem_insert_self _ _)) haj he
  by_cases he : c u = c v
  · have hdne : ∀ d : V → Fin 4, PC J (withPair u v D) d → d u ≠ d v :=
      fun d hd he' => hn c d hc hd ⟨fun _ => he', fun _ => he⟩
    exact ⟨huv c hc he, Or.inl ⟨fun c' hc' => by
      by_contra hn'
      exact hn c' d hc' hd ⟨fun h => False.elim (hn' h), fun h => False.elim (hdne d hd h)⟩,
      hdne⟩⟩
  · have hde : ∀ d : V → Fin 4, PC J (withPair u v D) d → d u = d v := by
      intro d hd
      by_contra hdne
      exact hn c d hc hd ⟨fun h => False.elim (he h), fun h => False.elim (hdne h)⟩
    exact ⟨huv d hd (hde d hd), Or.inr ⟨hde,
      fun c' hc' he' => hn c' d hc' hd ⟨fun _ => hde d hd, fun _ => he'⟩⟩⟩

private lemma Critical4.color_delete {S : Finset V} (hJ : Critical4 J S)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (ha : J.Adj x y) :
    ∃ c : V → Fin 4, PC (J.deleteEdges {s(x, y)}) S c :=
  hJ.edgeMinimal _ (J.deleteEdges_le _) ⟨x, hx, y, hy, ha, by simp⟩

private lemma PC.of_delete_of_notMem {A : Finset V} {c : V → Fin 4} {x y : V}
    (h : PC (J.deleteEdges {s(x, y)}) A c) (hx : x ∉ A ∨ y ∉ A) : PC J A c := by
  intro a ha b hb hab
  apply h a ha b hb
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hab, ?_⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hx.elim (fun h => h (by assumption)) (fun h => h (by assumption))

private lemma mem_withPair_left (h : PairSeparation J S u v E D) {x : V} (hx : x ∈ E) :
    x ∉ withPair u v D := by
  have hh := (h.mem_of_split (mem_union_left _ hx)).2
  intro hn
  exact Finset.disjoint_left.mp (BK.PairSeparation.disjoint h) hx
    ((mem_insert.mp ((mem_insert.mp hn).resolve_left hh.1)).resolve_left hh.2)

/-- On the side that forces different colors, no vertex can see both cut vertices. -/
lemma l310_no_common (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (heq : ∀ c : V → Fin 4, PC J (withPair u v E) c → c u = c v)
    {z : V} (hz : z ∈ D) (huz : J.Adj u z) (hvz : J.Adj v z) : False := by
  obtain ⟨c, hc⟩ := Critical4.color_delete hJ (BK.PairSeparation.hu h) (h.mem_of_split (mem_union_right _ hz)).1 huz
  have hE := PC.of_delete_of_notMem (hc.sub h.withPair_subset) (Or.inr (h.symm.mem_withPair_left hz))
  have he := heq c hE
  have hzS := (h.mem_of_split (mem_union_right _ hz)).1
  have hd : (J.deleteEdges {s(u, z)}).Adj v z := by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hvz, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨hvu, -⟩ | ⟨hvz, -⟩)
    · exact (BK.PairSeparation.ne h) hvu.symm
    · exact ((h.mem_of_split (mem_union_right _ hz)).2.2) hvz.symm
  apply hJ.noColor c
  intro a ha b hb hab
  by_cases hd' : s(a, b) = s(u, z)
  · rcases Sym2.eq_iff.mp hd' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    all_goals subst a; subst b
    · rw [he]
      exact hc v (BK.PairSeparation.hv h) z hzS hd
    · rw [he]
      exact (hc v (BK.PairSeparation.hv h) z hzS hd).symm
  · exact hc a ha b hb (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hd'⟩)

/-- A side forcing equal colors needs at least three neighbors of each cut vertex. -/
private lemma eq_side_degree (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (heq : ∀ c : V → Fin 4, PC J (withPair u v E) c → c u = c v) :
    3 ≤ (nb J E u).card := by
  by_contra hn
  have hsub : insert v E ⊆ S := (subset_insert u _).trans h.withPair_subset
  have hnot : u ∉ insert v E := by
    intro hu
    exact (mem_insert.mp hu).elim (BK.PairSeparation.ne h)
      (fun hx => (h.mem_of_split (mem_union_left _ hx)).2.1 rfl)
  obtain ⟨c, hc⟩ := hJ.vertexMinimal (insert v E) hsub (fun he => hnot (he.symm ▸ (BK.PairSeparation.hu h)))
  let banned := insert (c v) ((nb J E u).image c)
  have he : banned.card < (univ : Finset (Fin 4)).card := by
    have h1 := card_insert_le (a := c v) (s := (nb J E u).image c)
    have h2 := card_image_le (f := c) (s := nb J E u)
    dsimp only [banned]
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := not_subset.mp (fun hsub => (not_le_of_gt he) (card_le_card hsub))
  let e : V → Fin 4 := fun a => if a = u then k else c a
  have huv : ¬ J.Adj u v := (h.l310_relations hJ).1
  have hadj : ∀ a ∈ insert v E, J.Adj u a → k ≠ c a := by
    intro a ha had he
    have haE := (mem_insert.mp ha).resolve_left (fun e => huv (e ▸ had))
    exact hk (he.symm ▸ mem_insert_of_mem (mem_image.mpr ⟨a, mem_nb.mpr ⟨haE, had⟩, rfl⟩))
  have hpc : PC J (withPair u v E) e := by
    intro a ha b hb hab
    by_cases hau : a = u
    · subst a
      have hb' := (mem_insert.mp hb).resolve_left hab.ne.symm
      simpa [e, hab.ne.symm] using hadj b hb' hab
    · by_cases hbu : b = u
      · subst b
        have ha' := (mem_insert.mp ha).resolve_left hau
        simpa [e, hau] using (hadj a ha' hab.symm).symm
      · simpa [e, hau, hbu] using
          hc a ((mem_insert.mp ha).resolve_left hau) b ((mem_insert.mp hb).resolve_left hbu) hab
  have hh := heq e hpc
  have hh' : k = c v := by simpa [e, (BK.PairSeparation.ne h).symm] using hh
  exact hk (hh'.symm ▸ mem_insert_self _ _)

private lemma ne_side_degree (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (hne : ∀ c : V → Fin 4, PC J (withPair u v D) c → c u ≠ c v) :
    4 ≤ (nb J D u).card + (nb J D v).card := by
  by_contra hn
  have hsub := (subset_insert v D).trans ((subset_insert u (insert v D)).trans h.symm.withPair_subset)
  have huD : u ∉ D := fun h' => (h.mem_of_split (mem_union_right _ h')).2.1 rfl
  have hvD : v ∉ D := fun h' => (h.mem_of_split (mem_union_right _ h')).2.2 rfl
  obtain ⟨c, hc⟩ := hJ.vertexMinimal D hsub (fun he => huD (he.symm ▸ (BK.PairSeparation.hu h)))
  let banned := (nb J D u ∪ nb J D v).image c
  have he : banned.card < (univ : Finset (Fin 4)).card := by
    have h1 : banned.card ≤ (nb J D u ∪ nb J D v).card := card_image_le
    have h2 := card_union_le (nb J D u) (nb J D v)
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := not_subset.mp (fun hsub => (not_le_of_gt he) (card_le_card hsub))
  let e : V → Fin 4 := fun a => if a = u ∨ a = v then k else c a
  have huv : ¬ J.Adj u v := (h.l310_relations hJ).1
  have hadj : ∀ a ∈ D, ∀ b, b = u ∨ b = v → J.Adj b a → k ≠ c a := by
    intro a ha b hb had he
    apply hk
    exact mem_image.mpr ⟨a, mem_union.mpr (hb.elim
      (fun e => Or.inl (mem_nb.mpr ⟨ha, e ▸ had⟩))
      (fun e => Or.inr (mem_nb.mpr ⟨ha, e ▸ had⟩))), he.symm⟩
  have hforbid {a b : V} (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) : ¬ J.Adj a b := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact J.irrefl
    · exact huv
    · exact fun h => huv h.symm
    · exact J.irrefl
  apply hne e _ (by simp [e])
  intro a ha b hb hab
  by_cases ha' : a = u ∨ a = v <;> by_cases hb' : b = u ∨ b = v
  · exact False.elim (hforbid ha' hb' hab)
  · have hbD := (mem_insert.mp ((mem_insert.mp hb).resolve_left (fun h => hb' (Or.inl h)))).resolve_left
      (fun h => hb' (Or.inr h))
    simpa [e, ha', hb'] using hadj b hbD a ha' hab
  · have haD := (mem_insert.mp ((mem_insert.mp ha).resolve_left (fun h => ha' (Or.inl h)))).resolve_left
      (fun h => ha' (Or.inr h))
    simpa [e, ha', hb'] using (hadj a haD b hb' hab.symm).symm
  · have haD := (mem_insert.mp ((mem_insert.mp ha).resolve_left (fun h => ha' (Or.inl h)))).resolve_left
      (fun h => ha' (Or.inr h))
    have hbD := (mem_insert.mp ((mem_insert.mp hb).resolve_left (fun h => hb' (Or.inl h)))).resolve_left
      (fun h => hb' (Or.inr h))
    simpa [e, ha', hb'] using hc a haD b hbD hab

lemma l310_degrees (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5)
    (heq : ∀ c : V → Fin 4, PC J (withPair u v E) c → c u = c v)
    (hne : ∀ c : V → Fin 4, PC J (withPair u v D) c → c u ≠ c v) :
    (nb J E u).card = 3 ∧ (nb J E v).card = 3 ∧ (nb J D u).card = 2 ∧ (nb J D v).card = 2 ∧
      (nb J S u).card = 5 ∧ (nb J S v).card = 5 := by
  have huv := (h.l310_relations hJ).1
  have hsplit {x : V} (hxu : ¬ J.Adj x u) (hxv : ¬ J.Adj x v) :
      (nb J S x).card = (nb J E x).card + (nb J D x).card := by
    have he : nb J S x = nb J E x ∪ nb J D x := by
      ext a
      simp only [mem_nb, mem_union]
      have hp : a ∈ E ∨ a ∈ D ↔ a ∈ S ∧ a ≠ u ∧ a ≠ v := by
        rw [← mem_union, (BK.PairSeparation.split h)]
        simp only [mem_erase]
        tauto
      exact ⟨fun ⟨ha, haj⟩ => (hp.mpr ⟨ha, fun e => hxu (e ▸ haj), fun e => hxv (e ▸ haj)⟩).elim
        (fun h => Or.inl ⟨h, haj⟩) (fun h => Or.inr ⟨h, haj⟩),
        fun ha => ha.elim (fun ⟨ha, haj⟩ => ⟨(hp.mp (Or.inl ha)).1, haj⟩)
          (fun ⟨ha, haj⟩ => ⟨(hp.mp (Or.inr ha)).1, haj⟩)⟩
    rw [he, card_union_of_disjoint ((BK.PairSeparation.disjoint h).mono (nb_sub _ _) (nb_sub _ _))]
  have ht : PairSeparation J S v u E D :=
    (BK.PairSeparation.mk ((BK.PairSeparation.ne h).symm) ((BK.PairSeparation.hv h)) ((BK.PairSeparation.hu h)) ((BK.PairSeparation.left_ne h)) ((BK.PairSeparation.right_ne h)) ((BK.PairSeparation.split h).trans (by ext x; simp only [mem_erase]; tauto)) ((BK.PairSeparation.disjoint h)) ((BK.PairSeparation.noCross h)))
  have hswap (A : Finset V) : withPair u v A = withPair v u A := insert_comm _ _ _
  have heu := h.eq_side_degree hJ heq
  have hev := ht.eq_side_degree hJ (fun c hc => (heq c ((hswap E).symm ▸ hc)).symm)
  have hd := h.ne_side_degree hJ hne
  have hu := hsplit (J.irrefl) huv
  have hv := hsplit (fun haj => huv haj.symm) (J.irrefl)
  have hdu := hdeg u (BK.PairSeparation.hu h)
  have hdv := hdeg v (BK.PairSeparation.hv h)
  omega

private lemma two_neighbors (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5) : 2 ≤ (nb J E u).card := by
  rcases (h.l310_relations hJ).2 with ⟨heq, hne⟩ | ⟨heq, hne⟩
  · exact le_trans (by decide) (h.eq_side_degree hJ heq)
  · rw [(h.symm.l310_degrees hJ hdeg heq hne).2.2.1]

/-- Each side of a separating pair is connected. Thus there are exactly two components. -/
lemma l310_components (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5) : ConnectedOn J E ∧ ConnectedOn J D := by
  have connected {A B : Finset V} (h : PairSeparation J S u v A B) : ConnectedOn J A := by
    refine ⟨(BK.PairSeparation.left_ne h), ?_⟩
    intro X hXA hX hXN hcross
    let Y := A \ X
    have hY : Y.Nonempty := by
      obtain ⟨a, ha, haX⟩ := not_subset.mp (fun hsub => hXN (Subset.antisymm hXA hsub))
      exact ⟨a, mem_sdiff.mpr ⟨ha, haX⟩⟩
    have hXY : X ∪ Y = A := union_sdiff_of_subset hXA
    have hdXY : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    have hXB := (BK.PairSeparation.disjoint h).mono_left hXA
    have hYB := (BK.PairSeparation.disjoint h).mono_left (sdiff_subset (s := A) (t := X))
    have hsplitX : PairSeparation J S u v X (Y ∪ B) := by
      refine (BK.PairSeparation.mk ((BK.PairSeparation.ne h)) ((BK.PairSeparation.hu h)) ((BK.PairSeparation.hv h)) (hX) (?_) (?_) (?_) (?_))
      · obtain ⟨b, hb⟩ := (BK.PairSeparation.right_ne h)
        exact ⟨b, mem_union_right _ hb⟩
      · rw [← union_assoc, hXY, (BK.PairSeparation.split h)]
      · exact disjoint_union_right.mpr ⟨hdXY, hXB⟩
      · intro x hx y hy
        exact (mem_union.mp hy).elim (fun hy => hcross x hx y hy)
          (fun hy => (BK.PairSeparation.noCross h) x (hXA hx) y hy)
    have hsplitY : PairSeparation J S u v Y (X ∪ B) := by
      refine (BK.PairSeparation.mk ((BK.PairSeparation.ne h)) ((BK.PairSeparation.hu h)) ((BK.PairSeparation.hv h)) (hY) (?_) (?_) (?_) (?_))
      · obtain ⟨b, hb⟩ := (BK.PairSeparation.right_ne h)
        exact ⟨b, mem_union_right _ hb⟩
      · rw [← union_assoc, union_comm Y X, hXY, (BK.PairSeparation.split h)]
      · exact disjoint_union_right.mpr ⟨hdXY.symm, hYB⟩
      · intro x hx y hy
        exact (mem_union.mp hy).elim (fun hy => hcross.symm x hx y hy)
          (fun hy => (BK.PairSeparation.noCross h) x (sdiff_subset hx) y hy)
    have h2X := hsplitX.two_neighbors hJ hdeg
    have h2Y := hsplitY.two_neighbors hJ hdeg
    have h2B := h.symm.two_neighbors hJ hdeg
    have he : nb J X u ∪ nb J Y u = nb J A u := by
      rw [← hXY]
      ext x
      simp only [mem_union, mem_nb]
      tauto
    have hab : nb J A u ∪ nb J B u ⊆ nb J S u := union_subset
      (nb_mono (fun _ hx => (h.mem_of_split (mem_union_left _ hx)).1) _)
      (nb_mono (fun _ hx => (h.mem_of_split (mem_union_right _ hx)).1) _)
    have hh := (card_le_card hab).trans (hdeg u (BK.PairSeparation.hu h))
    rw [card_union_of_disjoint ((BK.PairSeparation.disjoint h).mono (nb_sub _ _) (nb_sub _ _)), ← he,
      card_union_of_disjoint (hdXY.mono (nb_sub _ _) (nb_sub _ _))] at hh
    omega
  exact ⟨connected h, connected h.symm⟩

private lemma critical_of_single_edge_color {K : SimpleGraph V} [DecidableRel K.Adj] {A : Finset V}
    (hn : ∀ c : V → Fin 4, ¬ PC K A c) (hpos : ∀ x ∈ A, ∃ y ∈ A, K.Adj x y)
    (hc : ∀ x ∈ A, ∀ y ∈ A, K.Adj x y → ∃ c : V → Fin 4, PC (K.deleteEdges {s(x, y)}) A c) :
    Critical4 K A := by
  refine (BK.Critical4.mk (hn) (?_) (?_))
  · intro B hB hBA
    obtain ⟨x, hx, hnx⟩ := not_subset.mp (fun h => hBA (Subset.antisymm hB h))
    obtain ⟨y, hy, hxy⟩ := hpos x hx
    obtain ⟨c, hc⟩ := hc x hx y hy hxy
    exact ⟨c, PC.of_delete_of_notMem (hc.sub hB) (Or.inl hnx)⟩
  · rintro L hLK ⟨x, hx, y, hy, hxy, hnxy⟩
    obtain ⟨c, hc⟩ := hc x hx y hy hxy
    refine ⟨c, fun a ha b hb hab => hc a ha b hb (SimpleGraph.deleteEdges_adj.mpr ⟨hLK hab, ?_⟩)⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnxy hab
    · exact hnxy hab.symm

private lemma adj_stays_left (h : PairSeparation J S u v E D) {x y : V}
    (hx : x ∈ E) (hy : y ∈ S) (hxy : J.Adj x y) : y ∈ withPair u v E := by
  by_cases hu : y = u
  · exact mem_insert.mpr (Or.inl hu)
  by_cases hv : y = v
  · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl hv)))
  have hU : y ∈ E ∪ D := (BK.PairSeparation.split h).symm ▸ mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, hy⟩⟩
  exact mem_insert_of_mem (mem_insert_of_mem ((mem_union.mp hU).resolve_right
    (fun hy => (BK.PairSeparation.noCross h) x hx y hy hxy)))

/-- Adding the cut edge on the equal-color side yields a critical graph. -/
lemma l310_add_edge (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (heq : ∀ c : V → Fin 4, PC J (withPair u v E) c → c u = c v)
    (hne : ∀ c : V → Fin 4, PC J (withPair u v D) c → c u ≠ c v) :
    Critical4 (J ⊔ SimpleGraph.edge u v) (withPair u v E) := by
  let K := J ⊔ SimpleGraph.edge u v
  have huA : u ∈ withPair u v E := mem_insert_self _ _
  have hvA : v ∈ withPair u v E := mem_insert_of_mem (mem_insert_self _ _)
  have huv : K.Adj u v := Or.inr ((SimpleGraph.edge_adj u v _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, (BK.PairSeparation.ne h)⟩)
  apply critical_of_single_edge_color
  · intro c hc
    exact hc u huA v hvA huv (heq c (fun a ha b hb haj => hc a ha b hb (Or.inl haj)))
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨v, hvA, huv⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨u, huA, huv.symm⟩
    have hxS := (h.mem_of_split (mem_union_left _ hx)).1
    have hm := hJ.min_degree hxS
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (nb J S x).card by omega)
    obtain ⟨hyS, haj⟩ := mem_nb.mp hy
    exact ⟨y, h.adj_stays_left hx hyS haj, Or.inl haj⟩
  · intro x hx y hy hxy
    by_cases e : s(x,y) = s(u,v)
    · obtain ⟨c, hc⟩ := h.side_colors hJ
      refine ⟨c, fun a ha b hb hab => ?_⟩
      obtain ⟨hab, hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
      rcases hab with hab | hab
      · exact hc a ha b hb hab
      · exact False.elim (hn (show s(a,b) = s(x,y) from
          ((Sym2.eq_iff.mpr ((SimpleGraph.edge_adj u v _ _).mp hab).1).trans e.symm)))
    · have hadj : J.Adj x y := hxy.resolve_right (fun hr => e (Sym2.eq_iff.mpr ((SimpleGraph.edge_adj u v _ _).mp hr).1))
      have hnot : x ∉ withPair u v D ∨ y ∉ withPair u v D := by
        have hp : x ∈ E ∨ y ∈ E := by
          by_contra hn
          push Not at hn
          obtain ⟨hnx, hny⟩ := hn
          have extpair {a : V} (ha : a ∈ withPair u v E) (hn : a ∉ E) : a = u ∨ a = v :=
            (mem_insert.mp ha).imp id (fun h => (mem_insert.mp h).resolve_right hn)
          rcases extpair hx hnx with hxu | hxv <;> rcases extpair hy hny with hyu | hyv
          · exact hadj.ne (hxu.trans hyu.symm)
          · exact e (Sym2.eq_iff.mpr (Or.inl ⟨hxu, hyv⟩))
          · exact e (Sym2.eq_iff.mpr (Or.inr ⟨hxv, hyu⟩))
          · exact hadj.ne (hxv.trans hyv.symm)
        exact hp.imp h.mem_withPair_left h.mem_withPair_left
      obtain ⟨c, hc⟩ := Critical4.color_delete hJ (h.withPair_subset hx) (h.withPair_subset hy) hadj
      have hd := PC.of_delete_of_notMem (hc.sub h.symm.withPair_subset) hnot
      have hne' := hne c hd
      refine ⟨c, fun a ha b hb hab => ?_⟩
      obtain ⟨hab, hn⟩ := SimpleGraph.deleteEdges_adj.mp hab
      rcases hab with hab | hab
      · exact hc a (h.withPair_subset ha) b (h.withPair_subset hb) (SimpleGraph.deleteEdges_adj.mpr ⟨hab, hn⟩)
      · rcases ((SimpleGraph.edge_adj u v _ _).mp hab).1 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · simpa [ha', hb'] using hne'
        · simpa [ha', hb'] using hne'.symm

/-- The representative map used to identify the cut vertices. -/
def identifyAt (u v : V) (x : V) : V := if x = v then u else x

/-- Identify the two cut vertices and keep the edges on the specified side. -/
def identified (J : SimpleGraph V) (u v : V) (D : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ x ∈ withPair u v D, ∃ y ∈ withPair u v D,
    J.Adj x y ∧ identifyAt u v x = a ∧ identifyAt u v y = b
  symm := ⟨by
    rintro a b ⟨hne, x, hx, y, hy, haj, hxa, hyb⟩
    exact ⟨hne.symm, y, hy, x, hx, haj.symm, hyb, hxa⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma image_identify (h : PairSeparation J S u v E D) {x : V}
    (hx : x ∈ withPair u v D) : identifyAt u v x ∈ insert u D := by
  rcases mem_insert.mp hx with e | hx
  · subst x
    simp [identifyAt, (BK.PairSeparation.ne h)]
  · rcases mem_insert.mp hx with e | hx
    · subst x
      simp [identifyAt]
    · by_cases he : x = v
      · simp [identifyAt, he]
      · exact mem_insert.mpr (Or.inr (by simpa only [identifyAt, if_neg he] using hx))

private lemma identifyAt_eq_of_outside {x y : V} (hx : x ≠ u) (_hx' : x ≠ v)
    (h : x = identifyAt u v y) : x = y := by
  by_cases hy : y = v
  · exact False.elim (hx (by simpa only [identifyAt, if_pos hy] using h))
  · simpa only [identifyAt, if_neg hy] using h

private lemma identifyAt_eq_ne_cases {x y : V} (hne : x ≠ y)
    (h : identifyAt u v x = identifyAt u v y) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact False.elim (hne (hx.trans hy.symm))
  · exact Or.inr ⟨hx, by simpa only [identifyAt, if_pos hx, if_neg hy] using h.symm⟩
  · exact Or.inl ⟨by simpa only [identifyAt, if_pos hy, if_neg hx] using h, hy⟩
  · exact False.elim (hne (by simpa only [identifyAt, if_neg hx, if_neg hy] using h))

private lemma identify_adj (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    {x y : V} (hx : x ∈ withPair u v D) (hy : y ∈ withPair u v D) (hxy : J.Adj x y) :
    (identified J u v D).Adj (identifyAt u v x) (identifyAt u v y) := by
  refine ⟨fun he => ?_, x, hx, y, hy, hxy, rfl, rfl⟩
  rcases identifyAt_eq_ne_cases hxy.ne he with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (h.l310_relations hJ).1 (ha ▸ hb ▸ hxy)
  · exact (h.l310_relations hJ).1 (ha ▸ hb ▸ hxy.symm)

/-- Identifying the cut vertices on the distinct-color side yields a critical graph. -/
lemma l310_identify (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5)
    (heq : ∀ c : V → Fin 4, PC J (withPair u v E) c → c u = c v)
    (hne : ∀ c : V → Fin 4, PC J (withPair u v D) c → c u ≠ c v) :
    Critical4 (identified J u v D) (insert u D) := by
  classical
  have hvN : v ∉ insert u D := by
    intro hv
    exact (mem_insert.mp hv).elim (BK.PairSeparation.ne h).symm (fun hx => (h.mem_of_split (mem_union_right _ hx)).2.2 rfl)
  have hf {x : V} (hx : x ∈ insert u D) : identifyAt u v x = x :=
    by
      have hn : x ≠ v := fun e => hvN (e ▸ hx)
      exact if_neg hn
  apply critical_of_single_edge_color
  · intro c hc
    let e : V → Fin 4 := c ∘ identifyAt u v
    have hpc : PC J (withPair u v D) e :=
      fun x hx y hy haj => hc _ (h.image_identify hx) _ (h.image_identify hy) (h.identify_adj hJ hx hy haj)
    exact hne e hpc (by simp [e, identifyAt, (BK.PairSeparation.ne h)])
  · intro x hx
    have ha : x ∈ withPair u v D := (mem_insert.mp hx).elim
      (fun e => mem_insert.mpr (Or.inl e)) (fun h => mem_insert_of_mem (mem_insert_of_mem h))
    have hn : (nb J D u).Nonempty := card_pos.mp (by rw [(h.l310_degrees hJ hdeg heq hne).2.2.1]; decide)
    obtain ⟨y, hy, haj⟩ : ∃ y ∈ withPair u v D, J.Adj x y := by
      rcases mem_insert.mp hx with rfl | hx
      · obtain ⟨y, hy⟩ := hn
        exact ⟨y, mem_insert_of_mem (mem_insert_of_mem (mem_nb.mp hy).1), (mem_nb.mp hy).2⟩
      · have hxS := (h.mem_of_split (mem_union_right _ hx)).1
        have hm := hJ.min_degree hxS
        obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (nb J S x).card by omega)
        obtain ⟨hyS, haj⟩ := mem_nb.mp hy
        exact ⟨y, h.symm.adj_stays_left hx hyS haj, haj⟩
    exact ⟨identifyAt u v y, h.image_identify hy, hf hx ▸ h.identify_adj hJ ha hy haj⟩
  · rintro a ha b hb ⟨hab, x, hx, y, hy, hxy, hxa, hyb⟩
    have hnd : x ∉ withPair u v E ∨ y ∉ withPair u v E := by
      have hh {a : V} (ha : a ∈ withPair u v D) : a = u ∨ a = v ∨ a ∈ D :=
        (mem_insert.mp ha).imp id mem_insert.mp
      have hu : ¬ J.Adj u v := (h.l310_relations hJ).1
      rcases hh hx with ex | ex | hxD
      · rcases hh hy with ey | ey | hyD
        · exact False.elim (hxy.ne (ex.trans ey.symm))
        · exact False.elim (hu (ex ▸ ey ▸ hxy))
        · exact Or.inr (h.symm.mem_withPair_left hyD)
      · rcases hh hy with ey | ey | hyD
        · exact False.elim (hu (ex ▸ ey ▸ hxy.symm))
        · exact False.elim (hxy.ne (ex.trans ey.symm))
        · exact Or.inr (h.symm.mem_withPair_left hyD)
      · exact Or.inl (h.symm.mem_withPair_left hxD)

    obtain ⟨c, hc⟩ := Critical4.color_delete hJ (h.symm.withPair_subset hx) (h.symm.withPair_subset hy) hxy
    have he := heq c (PC.of_delete_of_notMem (hc.sub h.withPair_subset) hnd)
    have hcolor {x : V} : c (identifyAt u v x) = c x := by
      by_cases hx : x = v <;> simp [identifyAt, hx, he]
    refine ⟨c, ?_⟩
    intro a' ha' b' hb' hab'
    obtain ⟨⟨_, x', hx', y', hy', hxy', hxa', hyb'⟩, hno⟩ := SimpleGraph.deleteEdges_adj.mp hab'
    rw [← hxa', ← hyb', hcolor, hcolor]
    apply hc x' (h.symm.withPair_subset hx') y' (h.symm.withPair_subset hy')
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hxy', ?_⟩
    intro he
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
    exact hno (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr
      (he.imp (fun ⟨e, f⟩ => ⟨hxa'.symm.trans (e ▸ hxa), hyb'.symm.trans (f ▸ hyb)⟩)
        (fun ⟨e, f⟩ => ⟨hxa'.symm.trans (e ▸ hyb), hyb'.symm.trans (f ▸ hxa)⟩))))

lemma l310_modified_degrees (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5)
    (heq : ∀ c : V → Fin 4, PC J (withPair u v E) c → c u = c v)
    (hne : ∀ c : V → Fin 4, PC J (withPair u v D) c → c u ≠ c v) :
    let K := J ⊔ SimpleGraph.edge u v
    let L := identified J u v D
    (∀ x ∈ withPair u v E, (nb K (withPair u v E) x).card ≤ 5) ∧
    (∀ x ∈ insert u D, (nb L (insert u D) x).card ≤ 5) ∧
    (nb K (withPair u v E) u).card = 4 ∧ (nb K (withPair u v E) v).card = 4 ∧
    (nb L (insert u D) u).card = 4 := by
  classical
  let K := J ⊔ SimpleGraph.edge u v
  let L := identified J u v D
  change (∀ x ∈ withPair u v E, (nb K (withPair u v E) x).card ≤ 5) ∧
    (∀ x ∈ insert u D, (nb L (insert u D) x).card ≤ 5) ∧
    (nb K (withPair u v E) u).card = 4 ∧ (nb K (withPair u v E) v).card = 4 ∧
    (nb L (insert u D) u).card = 4
  obtain ⟨hEu, hEv, hDu, hDv, _, _⟩ := h.l310_degrees hJ hdeg heq hne
  have huv := (h.l310_relations hJ).1
  have huv_sub (A : Finset V) : u ∈ withPair u v A ∧ v ∈ withPair u v A :=
    ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
  have hb {x y : V} (hx : x = u ∧ y = v ∨ x = v ∧ y = u) {a : V} :
      K.Adj x a ↔ J.Adj x a ∨ a = y := by
    change J.Adj x a ∨ (SimpleGraph.edge u v).Adj x a ↔ _
    rw [SimpleGraph.edge_adj]
    have hxy : x ≠ y := hx.elim (fun ⟨ex, ey⟩ => fun e => (BK.PairSeparation.ne h) (ex.symm.trans (e.trans ey)))
      (fun ⟨ex, ey⟩ => fun e => (BK.PairSeparation.ne h).symm (ex.symm.trans (e.trans ey)))
    have hn : a = y → x ≠ a := fun e => e.symm ▸ hxy
    have hp : (x = u ∧ a = v ∨ x = v ∧ a = u) ↔ a = y := by
      rcases hx with ⟨ex, ey⟩ | ⟨ex, ey⟩ <;> simp [ex, ey, (BK.PairSeparation.ne h), (BK.PairSeparation.ne h).symm]
    rw [hp]
    tauto
  have hbound {x y : V} (hx : x = u ∧ y = v ∨ x = v ∧ y = u) (hx3 : (nb J E x).card = 3) :
      (nb K (withPair u v E) x).card = 4 := by
    have hyE : y ∉ E := by
      intro hy
      have hh := (h.mem_of_split (mem_union_left _ hy)).2
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hh.2 rfl
      · exact hh.1 rfl
    have hye : nb K (withPair u v E) x = insert y (nb J E x) := by
      ext a
      simp only [mem_nb, mem_insert, withPair, hb hx]
      have hxy : ¬ J.Adj x y := hx.elim (fun ⟨ex, ey⟩ => fun haj => huv (ex ▸ ey ▸ haj))
        (fun ⟨ex, ey⟩ => fun haj => huv (ex ▸ ey ▸ haj.symm))
      have hn1 : a = x → ¬ J.Adj x a := fun e => e.symm ▸ J.irrefl
      have hn2 : a = y → ¬ J.Adj x a := fun e => e.symm ▸ hxy
      have hp : (a = u ∨ a = v ∨ a ∈ E) ↔ (a = x ∨ a = y ∨ a ∈ E) := by
        rcases hx with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · simp only [ex, ey]
        · simp only [ex, ey]; tauto
      rw [hp]
      constructor
      · rintro ⟨ham, haj | rfl⟩
        · exact Or.inr ⟨ham.resolve_left (fun e => hn1 e haj) |>.resolve_left (fun e => hn2 e haj), haj⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨haE, haj⟩)
        · exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩
        · exact ⟨Or.inr (Or.inr haE), Or.inl haj⟩
    rw [hye, card_insert_of_notMem (fun hy => hyE (mem_nb.mp hy).1), hx3]
  have hKu := hbound (Or.inl ⟨rfl, rfl⟩) hEu
  have hKv := hbound (Or.inr ⟨rfl, rfl⟩) hEv
  have hLu : nb L (insert u D) u = nb J D u ∪ nb J D v := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxN, hn, a, ha, b, hb, hab, hfa, hfb⟩ := mem_nb.mp hx
      have hxD := (mem_insert.mp hxN).resolve_left hn.symm
      have hxu : x ≠ u := hn.symm
      have hxv := (h.mem_of_split (mem_union_right _ hxD)).2.2
      have hbx : b = x := (identifyAt_eq_of_outside hxu hxv hfb.symm).symm
      subst b
      by_cases e : a = v
      · exact mem_union_right _ (mem_nb.mpr ⟨hxD, e ▸ hab⟩)
      · have hau : a = u := by simpa only [identifyAt, if_neg e] using hfa
        exact mem_union_left _ (mem_nb.mpr ⟨hxD, hau ▸ hab⟩)
    · intro hx
      have hxD : x ∈ D := (mem_union.mp hx).elim (fun h => (mem_nb.mp h).1) (fun h => (mem_nb.mp h).1)
      have hxv := (h.mem_of_split (mem_union_right _ hxD)).2.2
      have hxu := (h.mem_of_split (mem_union_right _ hxD)).2.1
      have hact : identifyAt u v x = x := if_neg hxv
      have hxpair : x ∈ withPair u v D := mem_insert_of_mem (mem_insert_of_mem hxD)
      refine mem_nb.mpr ⟨mem_insert_of_mem hxD, hxu.symm, ?_⟩
      rcases mem_union.mp hx with hx | hx
      · exact ⟨u, (huv_sub D).1, x, hxpair, (mem_nb.mp hx).2, by simp [identifyAt, (BK.PairSeparation.ne h)], hact⟩
      · exact ⟨v, (huv_sub D).2, x, hxpair, (mem_nb.mp hx).2, by simp [identifyAt], hact⟩
  have hLu4 : (nb L (insert u D) u).card = 4 := by
    have hd : Disjoint (nb J D u) (nb J D v) := Finset.disjoint_left.mpr
      fun x hx hy => h.l310_no_common hJ heq (mem_nb.mp hx).1 (mem_nb.mp hx).2 (mem_nb.mp hy).2
    rw [hLu, card_union_of_disjoint hd, hDu, hDv]
  refine ⟨?_, ?_, hKu, hKv, hLu4⟩
  · intro x hx
    by_cases hxu : x = u
    · simp [hxu, hKu]
    by_cases hxv : x = v
    · simp [hxv, hKv]
    have hsub : nb K (withPair u v E) x ⊆ nb J S x := by
      intro a ha
      obtain ⟨ha, haj⟩ := mem_nb.mp ha
      exact mem_nb.mpr ⟨h.withPair_subset ha, haj.resolve_right
        (fun h => ((SimpleGraph.edge_adj u v _ _).mp h).1.elim (fun h => hxu h.1) (fun h => hxv h.1))⟩
    exact (card_le_card hsub).trans (hdeg x (h.withPair_subset hx))
  · intro x hx
    rcases mem_insert.mp hx with rfl | hxD
    · rw [hLu4]
      decide
    · have hxs := h.mem_of_split (mem_union_right _ hxD)
      have hsub : nb L (insert u D) x ⊆ (nb J S x).image (identifyAt u v) := by
        intro a ha
        obtain ⟨_, _, p, hp, q, hq, hpq, hepx, heqa⟩ := mem_nb.mp ha
        have hxp := identifyAt_eq_of_outside hxs.2.1 hxs.2.2 hepx.symm
        subst p
        exact mem_image.mpr ⟨q, mem_nb.mpr ⟨h.symm.withPair_subset hq, hpq⟩, heqa⟩
      exact (card_le_card hsub).trans (card_image_le.trans (hdeg x hxs.1))

private lemma ConnectedOn.subset_part {A B C : Finset V} (hc : ConnectedOn J C)
    (hC : C ⊆ A ∪ B) (hAB : Anticomplete J A B) (hd : Disjoint A B) :
    C ⊆ A ∨ C ⊆ B := by
  by_cases hCA : C ⊆ A
  · exact Or.inl hCA
  · right
    by_contra hCB
    obtain ⟨a, ha, haB⟩ := not_subset.mp hCB
    obtain ⟨b, hb, hbA⟩ := not_subset.mp hCA
    have haA := (mem_union.mp (hC ha)).resolve_right haB
    apply hc.2 (C ∩ A) inter_subset_left ⟨a, mem_inter.mpr ⟨ha, haA⟩⟩
      (fun he => hbA (mem_inter.mp (he.symm ▸ hb)).2)
    intro a ha b hb
    have hbc := (mem_sdiff.mp hb).1
    have hba : b ∉ A := fun hbA => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨hbc, hbA⟩)
    exact hAB a (mem_inter.mp ha).2 b ((mem_union.mp (hC hbc)).resolve_left hba)

private lemma high_of_cut {K : SimpleGraph V} [DecidableRel K.Adj] {T A B : Finset V} {w : V}
    (h : PairSeparation K T u w A B) (hK : Critical4 K T)
    (hdeg : ∀ x ∈ T, (nb K T x).card ≤ 5) : (nb K T u).card = 5 := by
  rcases (h.l310_relations hK).2 with ⟨heq, hne⟩ | ⟨heq, hne⟩
  · exact (h.l310_degrees hK hdeg heq hne).2.2.2.2.1
  · exact (h.symm.l310_degrees hK hdeg heq hne).2.2.2.2.1

end PairSeparation

end

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

/-- Releases with the same opposite side give equal or disjoint support packs. -/
lemma releasable_support_disjoint {s : State G} (hG : Host G) (hs : s.Primary)
    {x y : V} (hx : x ∈ s.left) (hy : y ∈ s.left)
    (rx : s.ReleasableLeft x) (ry : s.ReleasableLeft y) :
    nb G s.right x = nb G s.right y ∨ Disjoint (nb G s.right x) (nb G s.right y) := by
  have red_support {x : V} (hx : x ∈ s.left) (hr : s.ReleasableLeft x) :
      nb G s.right x ∈ red G s.right := by
    have h := releasable_support hG hs hx hr
    have hv : x ∈ (s.vacateLeft hx).vacancies := mem_insert_self _ _
    have hd : 5 ≤ (nb G (s.vacateLeft hx).left x).card := by
      have he : nb G (s.left.erase x) x = nb G s.left x := by
        ext a
        simp only [mem_nb, mem_erase]
        exact ⟨fun ⟨⟨_, ha⟩, haj⟩ => ⟨ha, haj⟩, fun ⟨ha, haj⟩ => ⟨⟨haj.ne.symm, ha⟩, haj⟩⟩
      change 5 ≤ (nb G (s.left.erase x) x).card
      rw [he, h.2.2.1]
    exact (opposite_block hG (primary_vacate hs hx hr) hv hd).2.2
  have hrx := red_support hx rx
  have hry := red_support hy ry
  by_cases he : nb G s.right x = nb G s.right y
  · exact Or.inl he
  · exact Or.inr ((red_packing (G := G) s.right).disjoint _ hrx _ hry he)

private lemma treeComponent.erase_of_notMem {X C : Finset V} {x : V}
    (h : TreeComponent G X C) (hx : x ∉ C) : TreeComponent G (X.erase x) C :=
  ⟨fun _ ha => mem_erase.mpr ⟨fun e => hx (e ▸ ha), h.1 ha⟩, h.2.1,
    h.2.2.mono Subset.rfl (sdiff_subset_sdiff_left _ (erase_subset _ _))⟩

private lemma treeComponent.insert_of_anticomplete {X C : Finset V} {x : V}
    (h : TreeComponent G X C) (ha : ∀ z ∈ C, ¬ G.Adj x z) :
    TreeComponent G (insert x X) C := by
  refine ⟨h.1.trans (subset_insert _ _), h.2.1, ?_⟩
  intro a ha' b hb hab
  rcases mem_insert.mp (mem_sdiff.mp hb).1 with e | he
  · exact ha a ha' (e ▸ hab.symm)
  · exact h.2.2 a ha' b (mem_sdiff.mpr ⟨he, (mem_sdiff.mp hb).2⟩) hab

private lemma not_mem_treeComponent_of_ordinary {X C : Finset V} {x : V}
    (hx : x ∈ ordinary G X) (hC : TreeComponent G X C) : x ∉ C := by
  intro h
  obtain ⟨P, hp, hcov⟩ := tree_component_red hC
  exact (mem_sdiff.mp hx).2 (covered_mono hp (hcov.symm ▸ h))

private lemma erase_preserves_trees_of_releasable {s : State G} (hG : Host G) (hs : s.Primary)
    {x : V} (hx : x ∈ s.left) (hr : s.ReleasableLeft x) :
    treeComponents G (s.left.erase x) = treeComponents G s.left := by
  have h := releasable_support hG hs hx hr
  have hsub : treeComponents G s.left ⊆ treeComponents G (s.left.erase x) := by
    intro C hc
    have hC := mem_treeComponents.mp hc
    exact mem_treeComponents.mpr (treeComponent.erase_of_notMem hC (not_mem_treeComponent_of_ordinary h.1 hC))
  have ha := alpha_eq_edges_add_trees (G := G) s.left
  have hb := alpha_eq_edges_add_trees (G := G) (s.left.erase x)
  have he := edgeCount_erase (G := G) s.left x hx
  have hd := h.2.2.1
  unfold ReleasableLeft marginal at hr
  apply (eq_of_subset_of_card_le hsub ?_).symm
  unfold treeCount at ha hb
  omega

private lemma shared_support_tree_gain {s : State G} (hG : Host G) (hs : s.Primary)
    {x y : V} (hx : x ∈ s.left) (hy : y ∈ s.left) (hxy : x ≠ y) (haj : ¬ G.Adj x y)
    (rx : s.ReleasableLeft x) (ry : s.ReleasableLeft y) :
    let X := (s.left.erase x).erase y
    let new := treeComponents G X \ treeComponents G s.left
    (alpha G s.left : ℤ) - alpha G X = 10 - (new.card : ℤ) ∧
      ∀ C ∈ new, (nb G C x).Nonempty ∧ (nb G C y).Nonempty := by
  let X := (s.left.erase x).erase y
  let new := treeComponents G X \ treeComponents G s.left
  change (alpha G s.left : ℤ) - alpha G X = 10 - (new.card : ℤ) ∧ _
  have hx' := releasable_support hG hs hx rx
  have hy' := releasable_support hG hs hy ry
  have hT : treeComponents G s.left ⊆ treeComponents G X := by
    intro C hc
    have ht := mem_treeComponents.mp hc
    exact mem_treeComponents.mpr (treeComponent.erase_of_notMem
      (treeComponent.erase_of_notMem ht (not_mem_treeComponent_of_ordinary hx'.1 ht))
      (not_mem_treeComponent_of_ordinary hy'.1 ht))
  have hcount := card_sdiff_add_card_eq_card hT
  change new.card + (treeComponents G s.left).card = (treeComponents G X).card at hcount
  have haa := alpha_eq_edges_add_trees (G := G) s.left
  have hab := alpha_eq_edges_add_trees (G := G) X
  have he := edgeCount_erase (G := G) s.left x hx
  have he' := edgeCount_erase (G := G) (s.left.erase x) y (mem_erase.mpr ⟨hxy.symm, hy⟩)
  have hnb : nb G (s.left.erase x) y = nb G s.left y := by
    ext z
    simp only [mem_nb, mem_erase]
    exact ⟨fun ⟨⟨_, hz⟩, hadj⟩ => ⟨hz, hadj⟩,
      fun ⟨hz, hadj⟩ => ⟨⟨fun e => haj (e ▸ hadj.symm), hz⟩, hadj⟩⟩
  rw [hx'.2.2.1] at he
  rw [hnb, hy'.2.2.1] at he'
  change edgeCount G (s.left.erase x) = edgeCount G X + 5 at he'
  refine ⟨?_, ?_⟩
  · unfold treeCount at haa hab
    omega
  · intro C hc
    obtain ⟨hCX, hCold⟩ := mem_sdiff.mp hc
    have hC := mem_treeComponents.mp hCX
    have hxT := erase_preserves_trees_of_releasable hG hs hx rx
    have hyT := erase_preserves_trees_of_releasable hG hs hy ry
    have hadj {a : V} {Z : Finset V} (hXZ : insert a X = Z)
        (hZ : treeComponents G Z = treeComponents G s.left) : (nb G C a).Nonempty := by
      by_contra hn
      have hanti : ∀ z ∈ C, ¬ G.Adj a z := fun z hz ha => hn ⟨z, mem_nb.mpr ⟨hz, ha⟩⟩
      exact hCold (hZ ▸ mem_treeComponents.mpr (hXZ ▸ treeComponent.insert_of_anticomplete hC hanti))
    refine ⟨hadj ?_ hyT, hadj ?_ hxT⟩
    · dsimp only [X]
      rw [Finset.erase_right_comm, insert_erase (mem_erase.mpr ⟨hxy, hx⟩)]
    · exact insert_erase (mem_erase.mpr ⟨hxy.symm, hy⟩)

private lemma Pack.connected {A : Finset V} (h : Pack G A) : ConnectedOn G A := by
  refine ⟨card_pos.mp (by rw [h.2]; decide), ?_⟩
  intro B hB hBne hBA hcross
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨a, ha, haB⟩ := not_subset.mp (fun hsub => hBA (Subset.antisymm hB hsub))
  exact hcross b hb a (mem_sdiff.mpr ⟨ha, haB⟩) (h.1 b (hB hb) a ha (fun e => haB (e ▸ hb)))

private lemma Pack.tree {A : Finset V} (h : Pack G A) : TreeOfPacks G A := by
  have hcov : covered {A} = A := by simp [covered]
  have hun : unpacked A {A} = ∅ := by simp [unpacked, hcov]
  refine ⟨Pack.connected h, {A}, (BK.Packing.mk (?_) (?_) (?_)), hun, ?_⟩
  · intro a ha
    exact (mem_singleton.mp ha).symm ▸ h
  · intro a ha
    exact (mem_singleton.mp ha).symm ▸ Subset.rfl
  · intro a ha b hb hne
    exact False.elim (hne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm))
  · simp [packingCrossEdges, hun]

private lemma treeComponent_contains_clique {X C A : Finset V} (hC : TreeComponent G X C)
    (hA : Pack G A) (hAX : A ⊆ X) (hAC : (A ∩ C).Nonempty) : A ⊆ C := by
  obtain ⟨x, hx⟩ := hAC
  intro y hy
  by_contra hyn
  have hx' := mem_inter.mp hx
  exact hC.2.2 x hx'.2 y (mem_sdiff.mpr ⟨hAX hy, hyn⟩)
    (hA.1 x hx'.1 y hy (fun e => hyn (e ▸ hx'.2)))

private lemma no_tree_through_overlapping_packs {Y A B : Finset V} {y : V}
    (ha : Pack G A) (hb : Pack G B) (haY : A ⊆ Y) (hbY : B ⊆ Y)
    (hne : A ≠ B) (hi : (A ∩ B).Nonempty) (hyB : y ∈ B) :
    ∀ C ∈ treeComponents G Y, y ∉ C := by
  intro C hc hyC
  have hCt := mem_treeComponents.mp hc
  have hbC := treeComponent_contains_clique hCt hb hbY ⟨y, mem_inter.mpr ⟨hyB, hyC⟩⟩
  obtain ⟨x, hx⟩ := hi
  have hxC := hbC (mem_inter.mp hx).2
  obtain ⟨P, hP, hcov⟩ := tree_component_red hCt
  obtain ⟨R, hr, hxR⟩ := mem_covered.mp (hcov.symm ▸ hxC)
  have hR := hP hr
  have heA : A = R := by
    by_contra hne
    exact Finset.disjoint_left.mp (red_isolated hR ha haY hne) hxR (mem_inter.mp hx).1
  have heB : B = R := by
    by_contra hne
    exact Finset.disjoint_left.mp (red_isolated hR hb hbY hne) hxR (mem_inter.mp hx).2
  exact hne (heA.trans heB.symm)

private lemma nb_insert_self (Y : Finset V) (x : V) : nb G (insert x Y) x = nb G Y x := by
  ext a
  simp only [mem_nb, mem_insert]
  exact ⟨fun ⟨ha, haj⟩ => ⟨ha.resolve_left haj.ne.symm, haj⟩, fun ⟨ha, haj⟩ => ⟨Or.inr ha, haj⟩⟩

private lemma tree_count_add_le_of_overlapping_packs {Y A B : Finset V} {y : V}
    (ha : Pack G A) (hb : Pack G B) (haY : A ⊆ Y) (hbY : B ⊆ insert y Y)
    (hne : A ≠ B) (hi : (A ∩ B).Nonempty) (hyB : y ∈ B) :
    treeComponents G (insert y Y) ⊆ treeComponents G Y := by
  intro C hc
  have hyC := no_tree_through_overlapping_packs ha hb (haY.trans (subset_insert _ _)) hbY hne hi hyB C hc
  have hCt := mem_treeComponents.mp hc
  refine mem_treeComponents.mpr ⟨?_, hCt.2.1, hCt.2.2.mono Subset.rfl
    (sdiff_subset_sdiff_left _ (subset_insert y Y))⟩
  exact fun x hx => (mem_insert.mp (hCt.1 hx)).resolve_left (fun he => hyC (he ▸ hx))

/-- The two sides after releasing x, exchanging it for q, and transferring y. -/
private lemma shared_support_transfer {s : State G} (hG : Host G) (hs : s.Primary)
    {x y : V} (hx : x ∈ s.left) (hy : y ∈ s.left) (hxy : x ≠ y) (haj : ¬ G.Adj x y)
    (rx : s.ReleasableLeft x) (ry : s.ReleasableLeft y)
    {Q : Finset V} (hQx : nb G s.right x = Q) (hQy : nb G s.right y = Q) {q : V} (hq : q ∈ Q) :
    ∃ u t : State G, u.Primary ∧
      u.left = s.left.erase x ∧ u.right = insert x (s.right.erase q) ∧
      u.vacancies = insert q s.vacancies ∧
      q ∈ u.vacancies ∧ t.left = u.left.erase y ∧ t.right = insert y u.right ∧
      t.vacancies = u.vacancies ∧
      treeComponents G t.right ⊆ treeComponents G u.right ∧
      edgeCount G t.right = edgeCount G u.right + 3 ∧
      insert x (Q.erase q) ⊆ u.right ∧ Pack G (insert x (Q.erase q)) ∧
      insert x (Q.erase q) ∉ treeComponents G t.right := by
  have hx' := releasable_support hG hs hx rx
  have hQ := hQx ▸ hx'.2.2.2.1
  have hQY : Q ⊆ s.right := hQx ▸ nb_sub s.right x
  let p := (s.vacateLeft hx).swap
  have hp : p.Primary := primary_swap (primary_vacate hs hx rx)
  have hxV : x ∈ p.vacancies := mem_insert_self _ _
  have hxQ : x ∉ Q := fun h => (mem_nb.mp (hQx.symm ▸ h)).2.ne rfl
  have hF := hQ.extend hxQ (fun a ha => (mem_nb.mp (hQx.symm ▸ ha)).2)
  have hFsub : insert x Q ⊆ insert x p.left := insert_subset_insert _ hQY
  have h4 : (nb G p.left x).card = 4 := by change (nb G s.right x).card = 4; rw [hQx]; exact hQ.2
  have hal := (l34_four hG hp hxV hF hFsub h4).1 q (mem_insert_of_mem hq)
    (fun e => hxQ (e ▸ hq))
  obtain ⟨r, he⟩ := ExchangeLeft.exists_of_alternative hxV (hQY hq) hal
  let u := r.swap
  have hu : u.Primary := primary_swap (he.primary hp)
  have huL : u.left = s.left.erase x := by
    -- The right side of the exchange is the old left side with x removed.
    change r.right = _
    exact he.right_eq
  have huR : u.right = insert x (s.right.erase q) := by
    change r.left = _
    rw [he.left_eq]
    ext a
    simp only [p, swap, vacateLeft, mem_insert, mem_erase]
    have h : a = x → a ≠ q := fun e => e.symm ▸ (fun e => hxQ (e.symm ▸ hq))
    tauto
  have hqV : q ∈ u.vacancies := he.new_vacant
  have hyu : y ∈ u.left := by
    change y ∈ r.right
    rw [he.right_eq]
    exact mem_erase.mpr ⟨hxy.symm, hy⟩
  have hyQ : y ∉ Q := fun h => Finset.disjoint_left.mp s.sepSides hy (hQY h)
  have hyR : y ∉ u.right := fun h => Finset.disjoint_left.mp u.sepSides hyu h
  have hnb : nb G u.right y = Q.erase q := by
    rw [huR]
    ext a
    simp only [mem_nb, mem_erase, mem_insert]
    have he : a ∈ s.right ∧ G.Adj y a ↔ a ∈ Q := by rw [← hQy, mem_nb]
    have hx : a = x → ¬ G.Adj y a := fun e h => haj (e ▸ h.symm)
    tauto
  have hfree : FiveFree G (insert y u.right) := by
    intro F hFD hF
    have hyF := completion_contains (s := u.swap) hF hFD
    have hsub : F.erase y ⊆ nb G u.right y := fun a ha => mem_nb.mpr
      ⟨completion_erase_subset (s := u.swap) hFD ha, hF.1 y hyF a (mem_of_mem_erase ha)
        (mem_erase.mp ha).1.symm⟩
    have hc := card_le_card hsub
    rw [hnb, card_erase_of_mem hq, hQ.2, card_erase_of_mem hyF, hF.2] at hc
    omega
  let a := ((u.vacateLeft hyu).swap)
  have hva : y ∈ a.vacancies := mem_insert_self _ _
  let t := (a.fillLeft hva hfree).swap
  have htL : t.left = u.left.erase y := rfl
  have htR : t.right = insert y u.right := rfl
  have htV : t.vacancies = u.vacancies :=
    erase_insert (fun h => Finset.disjoint_left.mp u.sepLeft hyu h)
  let A := insert x (Q.erase q)
  let B := insert y (Q.erase q)
  have hA : Pack G A := by
    have heq : A = (insert x Q).erase q := by
      ext a
      simp only [A, mem_insert, mem_erase]
      have h : a = x → a ≠ q := fun e => e.symm ▸ (fun e => hxQ (e.symm ▸ hq))
      tauto
    exact heq.symm ▸ hF.erase_pack (mem_insert_of_mem hq)
  have hB : Pack G B := by
    refine ⟨(hQ.1.sub (erase_subset _ _)).insert (fun a ha _ => (mem_nb.mp
      (hQy.symm ▸ mem_of_mem_erase ha)).2), ?_⟩
    rw [card_insert_of_notMem (fun h => hyQ (mem_of_mem_erase h)), card_erase_of_mem hq, hQ.2]
  have hAu : A ⊆ u.right := huR.symm ▸ insert_subset_insert _ (fun a ha =>
    mem_erase.mpr ⟨(mem_erase.mp ha).1, hQY (mem_of_mem_erase ha)⟩)
  have hBt : B ⊆ t.right := htR.symm ▸ insert_subset_insert _ (hnb ▸ nb_sub u.right y)
  have hnAB : A ≠ B := fun h => hyR (hAu (h.symm ▸ mem_insert_self _ _))
  have hiAB : (A ∩ B).Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp (by rw [card_erase_of_mem hq, hQ.2]; decide : 0 < (Q.erase q).card)
    exact ⟨a, mem_inter.mpr ⟨mem_insert_of_mem ha, mem_insert_of_mem ha⟩⟩
  have htrees : treeComponents G t.right ⊆ treeComponents G u.right :=
    htR.symm ▸ tree_count_add_le_of_overlapping_packs hA hB hAu (htR ▸ hBt) hnAB hiAB (mem_insert_self _ _)
  have hlose : A ∉ treeComponents G t.right := by
    intro h
    have hyB : y ∈ B := mem_insert_self _ _
    have hs : B ⊆ A := treeComponent_contains_clique (mem_treeComponents.mp h) hB hBt
      (by rwa [inter_comm])
    exact hyR (hAu (hs hyB))
  refine ⟨u, t, hu, huL, huR, ?_, hqV, htL, htR, htV, htrees, ?_, hAu, hA, hlose⟩
  · change r.vacancies = _
    rw [he.vacancies_eq]
    change insert q ((insert x s.vacancies).erase x) = _
    rw [erase_insert (fun h => Finset.disjoint_left.mp s.sepLeft hx h)]
  · rw [htR, edgeCount_erase _ _ (mem_insert_self _ _), erase_insert hyR, nb_insert_self,
      hnb, card_erase_of_mem hq, hQ.2]

lemma l311_tree_gain {s : State G} (hG : Host G) (hs : s.Primary)
    {x y : V} (hx : x ∈ s.left) (hy : y ∈ s.left) (hxy : x ≠ y) (haj : ¬ G.Adj x y)
    (rx : s.ReleasableLeft x) (ry : s.ReleasableLeft y)
    (hshared : nb G s.right x = nb G s.right y) :
    3 ≤ (treeComponents G ((s.left.erase x).erase y) \ treeComponents G s.left).card := by
  let X := (s.left.erase x).erase y
  let new := treeComponents G X \ treeComponents G s.left
  let Q := nb G s.right x
  have hQ := (releasable_support hG hs hx rx).2.2.2.1
  have hQY : Q ⊆ s.right := nb_sub _ _
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hyQ : y ∉ Q := fun h => Finset.disjoint_left.mp s.sepSides hy (hQY h)
  have hgain := (shared_support_tree_gain hG hs hx hy hxy haj rx ry).1
  change (alpha G s.left : ℤ) - alpha G X = 10 - (new.card : ℤ) at hgain
  have hr : (alpha G s.left : ℤ) - alpha G (s.left.erase x) = 5 := rx
  change 3 ≤ new.card
  by_contra hn
  have transfer (q : V) (hq : q ∈ Q) :
      ∃ u t : State G, u.Primary ∧ t.Primary ∧ u.right = insert x (s.right.erase q) ∧
        t.right = insert y u.right ∧ t.vacancies = u.vacancies ∧ q ∈ u.vacancies ∧
        treeComponents G u.right = treeComponents G t.right ∧
        insert x (Q.erase q) ⊆ u.right ∧ Pack G (insert x (Q.erase q)) ∧
        insert x (Q.erase q) ∉ treeComponents G t.right := by
    obtain ⟨u, t, hu, huL, huR, _, hqV, htL, htR, htV, htree, hedge, hA, hP, hlose⟩ :=
      shared_support_transfer hG hs hx hy hxy haj rx ry (Q := Q) rfl hshared.symm hq
    have hΔ : (alpha G u.left : ℤ) - alpha G t.left = 5 - (new.card : ℤ) := by
      rw [htL, huL]
      change (alpha G (s.left.erase x) : ℤ) - alpha G X = _
      omega
    have hαu := alpha_eq_edges_add_trees (G := G) u.right
    have hαt := alpha_eq_edges_add_trees (G := G) t.right
    have hle := card_le_card htree
    have hprimary := hu t
    unfold treeCount at hαu hαt
    unfold value at hprimary
    rw [htV] at hprimary
    have hEqCard : (treeComponents G u.right).card = (treeComponents G t.right).card := by omega
    have ht : t.Primary := by
      intro a
      apply le_trans _ (hu a)
      unfold value
      rw [htV]
      omega
    exact ⟨u, t, hu, ht, huR, htR, htV, hqV, (eq_of_subset_of_card_le htree (by omega)).symm, hA, hP, hlose⟩
  have hanti : Anticomplete G Q (s.right \ Q) := by
    intro q hq a ha had
    obtain ⟨u, t, hu, ht, huR, htR, htV, hqV, -, hA, hP, -⟩ := transfer q hq
    let A := insert x (Q.erase q)
    have hqV' : q ∈ t.vacancies := htV.symm ▸ hqV
    have haY : a ∈ u.right := huR.symm ▸ mem_insert_of_mem
      (mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ hq), (mem_sdiff.mp ha).1⟩)
    have hqa : a ∈ nb G t.right q := mem_nb.mpr ⟨htR.symm ▸ mem_insert_of_mem haY, had⟩
    have hAT : insert y A ⊆ nb G t.right q := by
      have hyad : G.Adj q y := (mem_nb.mp (hshared ▸ (show q ∈ nb G s.right x from hq))).2.symm
      apply insert_subset (mem_nb.mpr ⟨htR.symm ▸ mem_insert_self _ _, hyad⟩)
      intro z hz
      have hzR : z ∈ t.right := htR.symm ▸ mem_insert_of_mem (hA hz)
      have hqz : G.Adj q z := by
        rcases mem_insert.mp hz with e | hz
        · exact e.symm ▸ (mem_nb.mp hq).2.symm
        · exact hQ.1 q hq z (mem_of_mem_erase hz) (mem_erase.mp hz).1.symm
      exact mem_nb.mpr ⟨hzR, hqz⟩
    have hyA : y ∉ A := by
      intro hx
      exact (mem_insert.mp hx).elim hxy.symm (fun h => hyQ (mem_of_mem_erase h))
    have h5 : (insert y A).card = 5 := by rw [card_insert_of_notMem hyA, hP.2]
    have hbound : (nb G t.right q).card ≤ 5 := by
      have := (vacancy_contacts_left ht hqV').1
      have := contacts_le hG q (s := t)
      omega
    have heq := eq_of_subset_of_card_le hAT (by omega)
    have hh := mem_insert.mp (heq.symm ▸ hqa)
    rcases hh with e | haA
    · exact Finset.disjoint_left.mp s.sepSides hy (e ▸ (mem_sdiff.mp ha).1)
    · rcases mem_insert.mp haA with e | haQ
      · exact Finset.disjoint_left.mp s.sepSides hx (e ▸ (mem_sdiff.mp ha).1)
      · exact (mem_sdiff.mp ha).2 (mem_of_mem_erase haQ)
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < Q.card by rw [hQ.2]; decide)
  obtain ⟨u, t, hu, ht, huR, htR, htV, hqV, he, hA, hP, hlose⟩ := transfer q hq
  have htree : TreeComponent G u.right (insert x (Q.erase q)) := by
    refine ⟨hA, Pack.tree hP, ?_⟩
    intro a ha b hb hab
    obtain ⟨hbR, hbA⟩ := mem_sdiff.mp hb
    rw [huR] at hbR
    have hbY := (mem_insert.mp hbR).resolve_left (fun e => hbA (e ▸ mem_insert_self _ _))
    have hbQ : b ∉ Q := fun h => hbA (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hbY).1, h⟩))
    rcases mem_insert.mp ha with e | ha
    · exact hbQ (mem_nb.mpr ⟨mem_of_mem_erase hbY, e ▸ hab⟩)
    · exact hanti a (mem_of_mem_erase ha) b (mem_sdiff.mpr ⟨mem_of_mem_erase hbY, hbQ⟩) hab
  exact hlose (he ▸ mem_treeComponents.mpr htree)

private lemma tree_contains_connected {J : SimpleGraph V} (hJG : J ≤ G)
    {X A C : Finset V} (hC : TreeComponent G X C) (hAc : ConnectedOn J A)
    (hAX : A ⊆ X) (hAC : (A ∩ C).Nonempty) : A ⊆ C := by
  have hd : Disjoint C (X \ C) :=
    Finset.disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have hu : A ⊆ C ∪ (X \ C) := by rwa [union_sdiff_of_subset hC.1]
  have ha : Anticomplete J C (X \ C) := fun a ha b hb haj => hC.2.2 a ha b hb (hJG haj)
  obtain ⟨z, hz⟩ := hAC
  exact (PairSeparation.ConnectedOn.subset_part hAc hu ha hd).resolve_right
    (fun h => Finset.disjoint_left.mp hd (mem_inter.mp hz).2 (h (mem_inter.mp hz).1))

private lemma bound_tree_parts_by_two {X : Finset V} {P : Finset (Finset V)}
    (hP : P ⊆ treeComponents G X) {x : V} {A B : Finset V}
    (hne : ∀ C ∈ P, (nb G C x).Nonempty)
    (hcover : nb G X x ⊆ A ∪ B)
    (ha : ∀ C ∈ P, ∀ D ∈ P, (A ∩ C).Nonempty → (A ∩ D).Nonempty → C = D)
    (hb : ∀ C ∈ P, ∀ D ∈ P, (B ∩ C).Nonempty → (B ∩ D).Nonempty → C = D) : P.card ≤ 2 := by
  let f : Finset V → Bool := fun C => decide ((A ∩ C).Nonempty)
  have hMb : ∀ C ∈ P, ¬ (A ∩ C).Nonempty → (B ∩ C).Nonempty := by
    intro C hC hn
    obtain ⟨z, hz⟩ := hne C hC
    obtain ⟨hzC, had⟩ := mem_nb.mp hz
    have hzX := (mem_treeComponents.mp (hP hC)).1 hzC
    have hzB := (mem_union.mp (hcover (mem_nb.mpr ⟨hzX, had⟩))).resolve_left
      (fun hz => hn ⟨z, mem_inter.mpr ⟨hz, hzC⟩⟩)
    exact ⟨z, mem_inter.mpr ⟨hzB, hzC⟩⟩
  have hf : Set.InjOn f (P : Set (Finset V)) := by
    intro C hC D hD he
    have he' : (A ∩ C).Nonempty ↔ (A ∩ D).Nonempty := by
      by_cases hC : (A ∩ C).Nonempty <;> by_cases hD : (A ∩ D).Nonempty <;> simp [f, hC, hD] at he ⊢
    by_cases hC' : (A ∩ C).Nonempty
    · exact ha C hC D hD hC' (he'.mp hC')
    · exact hb C hC D hD (hMb C hC hC') (hMb D hD (fun h => hC' (he'.mpr h)))
  simpa using card_le_card_of_injOn (t := (univ : Finset Bool)) f (fun _ _ => mem_univ _) hf

private lemma tree_parts_connected_bucket {J : SimpleGraph V} (hJG : J ≤ G)
    {X A : Finset V} {P : Finset (Finset V)} (hP : P ⊆ treeComponents G X)
    (hc : ConnectedOn J A) (hAX : A ⊆ X) :
    ∀ C ∈ P, ∀ D ∈ P, (A ∩ C).Nonempty → (A ∩ D).Nonempty → C = D := by
  intro C hC D hD hAC hAD
  have hAC' := tree_contains_connected hJG (mem_treeComponents.mp (hP hC)) hc hAX hAC
  have hAD' := tree_contains_connected hJG (mem_treeComponents.mp (hP hD)) hc hAX hAD
  by_contra hn
  obtain ⟨a, ha⟩ := hc.1
  exact Finset.disjoint_left.mp (treeComponents_disjoint (hP hC) (hP hD) hn) (hAC' ha) (hAD' ha)

private lemma tree_parts_single_bucket {X B : Finset V} {P : Finset (Finset V)}
    (hP : P ⊆ treeComponents G X) (hB : B.card ≤ 1) :
    ∀ C ∈ P, ∀ D ∈ P, (B ∩ C).Nonempty → (B ∩ D).Nonempty → C = D := by
  intro C hC D hD hBC hBD
  obtain ⟨a, ha⟩ := hBC
  obtain ⟨b, hb⟩ := hBD
  have he := card_le_one.mp hB a (mem_inter.mp ha).1 b (mem_inter.mp hb).1
  by_contra hn
  exact Finset.disjoint_left.mp (treeComponents_disjoint (hP hC) (hP hD) hn)
    (mem_inter.mp ha).2 (he.symm ▸ (mem_inter.mp hb).2)

lemma l311_adj_of_shared {s : State G} (hG : Host G) (hs : s.Primary)
    {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V} (hJ : Critical4 J S)
    (hJG : J ≤ G) (hS : S ⊆ s.left) {x y : V} (hx : x ∈ S) (hy : y ∈ s.left) (hxy : x ≠ y)
    (rx : s.ReleasableLeft x) (ry : s.ReleasableLeft y) (hshared : nb G s.right x = nb G s.right y) :
    G.Adj x y := by
  by_contra haj
  let X := (s.left.erase x).erase y
  let P := treeComponents G X \ treeComponents G s.left
  have h3 : 3 ≤ P.card := l311_tree_gain hG hs (hS hx) hy hxy haj rx ry hshared
  have hP : P ⊆ treeComponents G X := sdiff_subset
  have hPnon : ∀ C ∈ P, (nb G C x).Nonempty := fun C hC =>
    ((shared_support_tree_gain hG hs (hS hx) hy hxy haj rx ry).2 C hC).1
  have hG5 := (releasable_support hG hs (hS hx) rx).2.2.1
  have hJ4 := hJ.min_degree hx
  have hJ5 : ∀ z ∈ S, (nb J S z).card ≤ 5 :=
    fun z hz => (critical_degrees hG hs hJ hJG hS hz).2.2.2.1
  have hJn : nb J S x ⊆ nb G X x := by
    intro z hz
    obtain ⟨hzS, hadj⟩ := mem_nb.mp hz
    have ha := hJG hadj
    exact mem_nb.mpr ⟨mem_erase.mpr ⟨fun e => haj (e ▸ ha), mem_erase.mpr ⟨ha.ne.symm, hS hzS⟩⟩, ha⟩
  have hN : nb G X x ⊆ nb G s.left x := nb_mono ((erase_subset _ _).trans (erase_subset _ _)) _
  have hsmall : (nb G X x \ nb J S x).card ≤ 1 := by
    have hd := card_sdiff_add_card_eq_card hJn
    have hc := (card_le_card hN).trans (le_of_eq hG5)
    omega
  have Csubset : (S.erase x).erase y ⊆ X := by
    intro z hz
    obtain ⟨hzy, hzx, hzS⟩ := by
      simpa only [mem_erase] using hz
    exact mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hS hzS⟩⟩
  have apply_connected {A : Finset V} (hAc : ConnectedOn J A) (hAX : A ⊆ X)
      (hJA : nb J S x ⊆ A) : P.card ≤ 2 := by
    have hcover : nb G X x ⊆ A ∪ (nb G X x \ nb J S x) := by
      intro z hz
      by_cases hj : z ∈ nb J S x
      · exact mem_union_left _ (hJA hj)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, hj⟩)
    exact bound_tree_parts_by_two hP hPnon hcover (tree_parts_connected_bucket hJG hP hAc hAX)
      (tree_parts_single_bucket hP hsmall)
  have hJA : nb J S x ⊆ (S.erase x).erase y := by
    intro z hz
    obtain ⟨hzS, hadj⟩ := mem_nb.mp hz
    exact mem_erase.mpr ⟨fun e => haj (e ▸ hJG hadj), mem_erase.mpr ⟨hadj.ne.symm, hzS⟩⟩
  have h2 : P.card ≤ 2 := by
    by_cases hyS : y ∈ S
    · by_cases hconnected : ConnectedOn J ((S.erase x).erase y)
      · exact apply_connected hconnected Csubset hJA
      · have hnon : ((S.erase x).erase y).Nonempty := by
          have hcard := hJ.card_ge_five
          have hy' : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hyS⟩
          apply card_pos.mp
          rw [card_erase_of_mem hy', card_erase_of_mem hx]
          omega
        have hex : ∃ E ⊆ (S.erase x).erase y, E.Nonempty ∧ E ≠ (S.erase x).erase y ∧
            Anticomplete J E (((S.erase x).erase y) \ E) := by
          unfold ConnectedOn at hconnected
          push Not at hconnected
          exact hconnected hnon
        obtain ⟨E, hEI, hE, hEne, hED⟩ := hex
        let D := ((S.erase x).erase y) \ E
        have hD : D.Nonempty := by
          obtain ⟨d, hd, hn⟩ := not_subset.mp (fun h => hEne (Subset.antisymm hEI h))
          exact ⟨d, mem_sdiff.mpr ⟨hd, hn⟩⟩
        have hp : PairSeparation J S x y E D :=
          (BK.PairSeparation.mk (hxy) (hx) (hyS) (hE) (hD) (union_sdiff_of_subset hEI) (
            Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha)) (hED))
        have h5 := hp.high_of_cut hJ hJ5
        have he := (critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 h5
        have hc := hp.l310_components hJ hJ5
        have hcover : nb G X x ⊆ E ∪ D := by
          rw [(BK.PairSeparation.split hp)]
          exact hN.trans (he.2 ▸ hJA)
        exact bound_tree_parts_by_two hP hPnon hcover
          (tree_parts_connected_bucket hJG hP hc.1 (hEI.trans Csubset))
          (tree_parts_connected_bucket hJG hP hc.2 (sdiff_subset.trans Csubset))
    · have he : (S.erase x).erase y = S.erase x := erase_eq_of_notMem
        (fun h => hyS (mem_of_mem_erase h))
      exact apply_connected (he.symm ▸ hJ.connected_erase hx) Csubset hJA
  omega

end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]

def highs : Finset U := univ.filter (fun v => J.degree v = 5)

def lows : Finset U := univ \ highs J

lemma lows_card_add_highs_card : (lows J).card + (highs J).card = Fintype.card U := by
  rw [lows,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

lemma lows_degree (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5)
    {v : U} (hv : v ∈ lows J) : J.degree v = 4 := by
  have hn : J.degree v ≠ 5 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := hmin v
  have := hmax v
  omega

private lemma sum_degree_highs :
    ∑ v ∈ highs J, J.degree v = (highs J).card * 5 := by
  calc
    _ = ∑ _v ∈ highs J, (5 : ℕ) := sum_congr rfl fun v hv => (mem_filter.mp hv).2
    _ = _ := by simp

private lemma sum_degree_lows (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    ∑ v ∈ lows J, J.degree v = (lows J).card * 4 := by
  calc
    _ = ∑ _v ∈ lows J, (4 : ℕ) := sum_congr rfl fun v hv => lows_degree J hmin hmax hv
    _ = _ := by simp

/-- The low/high degree sum and its parity consequence. -/
lemma low_high_degree_sum (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    2 * J.edgeFinset.card = 4 * (lows J).card + 5 * (highs J).card ∧ Even (highs J).card := by
  have hsum := J.sum_degrees_eq_twice_card_edges
  have hUnion : highs J ∪ lows J = univ := union_sdiff_of_subset (subset_univ _)
  have hd : Disjoint (highs J) (lows J) := disjoint_sdiff
  rw [← hUnion, sum_union hd, sum_degree_highs J, sum_degree_lows J hmin hmax] at hsum
  refine ⟨by omega,⟨(highs J).card / 2,?_⟩⟩
  omega

lemma degree_density_identity (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    (9 : ℤ) * Fintype.card U - 4 * J.edgeFinset.card = (lows J).card - (highs J).card := by
  have he := (low_high_degree_sum J hmin hmax).1
  have hc := lows_card_add_highs_card J
  omega

/-- The non-Ore branch of (10), with H1 passed as an argument. -/
lemma non_ore_density (h1 : DensityH1) (hn : ¬ J.Colorable 4)
    (hm : ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) (hOre : ¬ FiveOre J)
    (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    (lows J).card ≤ (highs J).card + 2 := by
  have hd := h1 U J hn hm hOre
  have he : J.edgeSet.ncard = J.edgeFinset.card := by
    rw [← J.coe_edgeFinset,Set.ncard_coe_finset]
  rw [he] at hd
  have h := degree_density_identity J hmin hmax
  omega

namespace Detachable

variable {J} {S E D : Finset U} {u v : U}

private lemma mem_sides (h : Detachable J S u v E D) {x : U} :
    x ∈ E ∪ D ↔ x ∈ S ∧ x ≠ u ∧ x ≠ v := by
  rw [(BK.PairSeparation.split (BK.Detachable.sep h))]
  simp only [mem_erase]
  tauto

private lemma has_endpoint_neighbor (h : Detachable J S u v E D) (hJ : Critical4 J S)
    {x : U} (hx : x ∈ D) : J.Adj x u ∨ J.Adj x v := by
  have hxS := (h.mem_sides.mp (mem_union_right _ hx)).1
  by_contra hn
  push Not at hn
  have hSub : nb J S x ⊆ D.erase x := by
    intro a ha
    obtain ⟨haS,hAdj⟩ := mem_nb.mp ha
    have ha' := h.mem_sides.mpr ⟨haS,fun e => hn.1 (e ▸ hAdj),fun e => hn.2 (e ▸ hAdj)⟩
    exact mem_erase.mpr ⟨hAdj.ne.symm,(mem_union.mp ha').resolve_left
      (fun hE => (BK.PairSeparation.noCross (BK.Detachable.sep h)) a hE x hx hAdj.symm)⟩
  have hle := card_le_card hSub
  rw [card_erase_of_mem hx,(BK.Detachable.four h)] at hle
  have hh := hJ.min_degree hxS
  omega

/-- The detachable side forces distinct colors at the endpoints. -/
lemma color_relations (h : Detachable J S u v E D) (hJ : Critical4 J S) :
    (∀ c : U → Fin 4, PC J (insert u (insert v E)) c → c u = c v) ∧
    (∀ c : U → Fin 4, PC J (insert u (insert v D)) c → c u ≠ c v) := by
  have hDiff (c : U → Fin 4) (hc : PC J (insert u (insert v D)) c) : c u ≠ c v := by
    intro hn
    have hInj : Set.InjOn c (D : Set U) := fun a ha b hb he => by
      by_contra hne
      exact hc a (mem_insert_of_mem (mem_insert_of_mem ha)) b (mem_insert_of_mem (mem_insert_of_mem hb))
        ((BK.Detachable.clique h) a ha b hb hne) he
    have he : D.image c = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn hInj,(BK.Detachable.four h),card_univ,Fintype.card_fin]
    obtain ⟨x,hx,hEq⟩ := mem_image.mp (he.symm ▸ (mem_univ (c u)))
    rcases h.has_endpoint_neighbor hJ hx with hAdj | hAdj
    · exact hc x (mem_insert_of_mem (mem_insert_of_mem hx)) u (mem_insert_self _ _) hAdj hEq
    · exact hc x (mem_insert_of_mem (mem_insert_of_mem hx)) v (mem_insert_of_mem (mem_insert_self _ _))
        hAdj (hEq.trans hn)
  refine ⟨?_,hDiff⟩
  rcases ((BK.Detachable.sep h).l310_relations hJ).2 with hRel | hRel
  · exact hRel.1
  · have hsub : insert u (insert v D) ⊆ S := insert_subset (BK.PairSeparation.hu (BK.Detachable.sep h)) (insert_subset (BK.PairSeparation.hv (BK.Detachable.sep h))
      (fun x hx => (h.mem_sides.mp (mem_union_right _ hx)).1))
    have hn : insert u (insert v D) ≠ S := by
      intro he
      obtain ⟨x,hx⟩ := (BK.PairSeparation.left_ne (BK.Detachable.sep h))
      obtain ⟨hxS,hxu,hxv⟩ := h.mem_sides.mp (mem_union_left _ hx)
      exact disjoint_left.mp (BK.PairSeparation.disjoint (BK.Detachable.sep h)) hx
        ((mem_insert.mp ((mem_insert.mp (he.symm ▸ hxS)).resolve_left hxu)).resolve_left hxv)
    obtain ⟨c,hc⟩ := hJ.vertexMinimal _ hsub hn
    exact False.elim (hDiff c hc (hRel.1 c hc))

/-- Each clique vertex has exactly one contact among the two endpoints. -/
lemma endpoint_contacts (h : Detachable J S u v E D) (hJ : Critical4 J S)
    {x : U} (hx : x ∈ D) :
    (J.Adj x u ∧ ¬ J.Adj x v) ∨ (J.Adj x v ∧ ¬ J.Adj x u) := by
  have hn := (BK.Detachable.sep h).l310_no_common hJ (h.color_relations hJ).1 hx
  exact (h.has_endpoint_neighbor hJ hx).elim
    (fun ha => Or.inl ⟨ha,fun hb => hn ha.symm hb.symm⟩)
    (fun hb => Or.inr ⟨hb,fun ha => hn ha.symm hb.symm⟩)

lemma low (h : Detachable J S u v E D) (hJ : Critical4 J S) {x : U} (hx : x ∈ D) :
    (nb J S x).card = 4 := by
  have hCount {a b : U} (e : a = u ∧ b = v ∨ a = v ∧ b = u)
      (ha : J.Adj x a) (hb : ¬ J.Adj x b) :
      nb J S x = insert a (D.erase x) := by
    have haS : a ∈ S := e.elim (fun h' => h'.1.symm ▸ (BK.PairSeparation.hu (BK.Detachable.sep h))) (fun h' => h'.1.symm ▸ (BK.PairSeparation.hv (BK.Detachable.sep h)))
    ext y
    simp only [mem_nb,mem_insert,mem_erase]
    constructor
    · intro ⟨hyS,hyJ⟩
      by_cases hay : y = a
      · exact Or.inl hay
      have hby : y ≠ b := fun he => hb (he ▸ hyJ)
      have hSide : y ∈ E ∪ D := h.mem_sides.mpr ⟨hyS,
        e.elim (fun h' => h'.1 ▸ hay) (fun h' => h'.2 ▸ hby),
        e.elim (fun h' => h'.2 ▸ hby) (fun h' => h'.1 ▸ hay)⟩
      exact Or.inr ⟨hyJ.ne.symm,(mem_union.mp hSide).resolve_left (fun hE => (BK.PairSeparation.noCross (BK.Detachable.sep h)) y hE x hx hyJ.symm)⟩
    · rintro (rfl | ⟨hxy,hyD⟩)
      · exact ⟨haS,ha⟩
      · exact ⟨(h.mem_sides.mp (mem_union_right _ hyD)).1,(BK.Detachable.clique h) x hx y hyD hxy.symm⟩
  rcases h.endpoint_contacts hJ hx with hc | hc
  · rw [hCount (Or.inl ⟨rfl,rfl⟩) hc.1 hc.2,
      card_insert_of_notMem (fun h' => (h.mem_sides.mp (mem_union_right _ (mem_of_mem_erase h'))).2.1 rfl),
      card_erase_of_mem hx,(BK.Detachable.four h)]
  · rw [hCount (Or.inr ⟨rfl,rfl⟩) hc.1 hc.2,
      card_insert_of_notMem (fun h' => (h.mem_sides.mp (mem_union_right _ (mem_of_mem_erase h'))).2.2 rfl),
      card_erase_of_mem hx,(BK.Detachable.four h)]

end Detachable

private lemma degree_through_equiv {M W : Type} [Fintype M] [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj] (e : M ≃ W) (x : W) :
    K.degree x = (univ.filter fun m => K.Adj x (e m)).card := by
  have he : (univ.filter fun m => K.Adj x (e m)).image e = K.neighborFinset x := by
    ext v
    simp only [mem_image,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨m,hm,he⟩ => he ▸ hm,fun hv => ⟨e.symm v,by simpa using hv,e.apply_symm_apply v⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← he, card_image_of_injective _ e.injective]

private lemma card_filter_sum {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (p : M ⊕ N → Prop) [DecidablePred p] :
    (univ.filter p).card = ((univ : Finset M).filter (fun a => p (.inl a))).card +
      ((univ : Finset N).filter (fun b => p (.inr b))).card := by
  have he : univ.filter p =
      (((univ : Finset M).filter (fun a => p (.inl a))).map Function.Embedding.inl) ∪
      (((univ : Finset N).filter (fun b => p (.inr b))).map Function.Embedding.inr) := by
    ext x
    cases x <;> simp
  rw [he,card_union_of_disjoint,card_map,card_map]
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,_,ha⟩ := mem_map.mp hv
  obtain ⟨b,_,hb⟩ := mem_map.mp hw
  cases ha.trans hb.symm

/-- Degrees at the Ore composition endpoints and the split vertex. -/
lemma OreComposition.degree_ends {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    let L := (B.neighborFinset z).filter (fun n => n ∈ S)
    let R := (B.neighborFinset z).filter (fun n => n ∉ S)
    L.card + R.card = B.degree z ∧
      K.degree (e (.inl x)) = A.degree x - 1 + L.card ∧
      K.degree (e (.inl y)) = A.degree y - 1 + R.card := by
  classical
  obtain ⟨hxy,_,_,hLeft,_,hCross⟩ := h
  let L := (B.neighborFinset z).filter (fun n => n ∈ S)
  let R := (B.neighborFinset z).filter (fun n => n ∉ S)
  have hSum : L.card + R.card = B.degree z :=
    card_filter_add_card_filter_not (fun n => n ∈ S)
  have hxLeft : ((univ : Finset M).filter (fun m => K.Adj (e (.inl x)) (e (.inl m)))).card =
      A.degree x - 1 := by
    have he : ((univ : Finset M).filter (fun m => K.Adj (e (.inl x)) (e (.inl m)))) =
        (A.neighborFinset x).erase y := by
      ext m
      simp only [mem_filter,mem_erase,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      have eq : s(x,m) = s(x,y) ↔ m = y :=
        ⟨fun h => (Sym2.eq_iff.mp h).elim And.right (fun h => False.elim (hxy.ne h.1)),
          fun h => h ▸ rfl⟩
      exact ⟨fun ⟨h,h'⟩ => ⟨fun e => h' (eq.mpr e),h⟩,fun ⟨h,h'⟩ => ⟨h',fun e => h (eq.mp e)⟩⟩
    rw [he,card_erase_of_mem ((A.mem_neighborFinset x y).mpr hxy),SimpleGraph.card_neighborFinset_eq_degree]
  have hyLeft : ((univ : Finset M).filter (fun m => K.Adj (e (.inl y)) (e (.inl m)))).card =
      A.degree y - 1 := by
    have he : ((univ : Finset M).filter (fun m => K.Adj (e (.inl y)) (e (.inl m)))) =
        (A.neighborFinset y).erase x := by
      ext m
      simp only [mem_filter,mem_erase,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      have eq : s(y,m) = s(x,y) ↔ m = x :=
        ⟨fun h => (Sym2.eq_iff.mp h).elim (fun h => False.elim (hxy.ne h.1.symm)) And.right,
          fun h => h ▸ Sym2.eq_swap⟩
      exact ⟨fun ⟨h,h'⟩ => ⟨fun e => h' (eq.mpr e),h⟩,fun ⟨h,h'⟩ => ⟨h',fun e => h (eq.mp e)⟩⟩
    rw [he,card_erase_of_mem ((A.mem_neighborFinset y x).mpr hxy.symm),SimpleGraph.card_neighborFinset_eq_degree]
  have hRight (a : M) (F : Finset N) (p : N → Prop) [DecidablePred p]
      (hF : F = (B.neighborFinset z).filter p)
      (hi : ∀ n : {n : N // n ≠ z}, K.Adj (e (.inl a)) (e (.inr n)) ↔ B.Adj z n.val ∧ p n.val) :
      ((univ : Finset {n : N // n ≠ z}).filter (fun n => K.Adj (e (.inl a)) (e (.inr n)))).card = F.card := by
    let f : {n : N // n ≠ z} ↪ N := Function.Embedding.subtype _
    have he : ((univ : Finset {n : N // n ≠ z}).filter
        (fun n => K.Adj (e (.inl a)) (e (.inr n)))).map f = F := by
      ext n
      rw [hF,mem_filter,SimpleGraph.mem_neighborFinset]
      constructor
      · rintro hn
        obtain ⟨m,hm,rfl⟩ := mem_map.mp hn
        exact (hi m).mp (mem_filter.mp hm).2
      · intro hn
        exact mem_map.mpr ⟨⟨n,hn.1.ne.symm⟩,mem_filter.mpr ⟨mem_univ _,(hi _).mpr hn⟩,rfl⟩
    rw [← he,card_map]
  have hXL := hRight x L (fun n => n ∈ S) rfl (fun n => by simpa [hxy.ne] using hCross x n)
  have hYR := hRight y R (fun n => n ∉ S) rfl (fun n => by simpa [hxy.ne.symm] using hCross y n)
  have hxSum := degree_through_equiv (K := K) e (e (.inl x))
  have hySum := degree_through_equiv (K := K) e (e (.inl y))
  rw [card_filter_sum,hxLeft,hXL] at hxSum
  rw [card_filter_sum,hyLeft,hYR] at hySum
  exact ⟨hSum,hxSum,hySum⟩

lemma OreComposition.other_degrees {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    (∀ m, m ≠ x → m ≠ y → K.degree (e (.inl m)) = A.degree m) ∧
      ∀ n : {n : N // n ≠ z}, K.degree (e (.inr n)) = B.degree n.val := by
  classical
  obtain ⟨hxy,_,_,hLeft,hRight,hCross⟩ := h
  constructor
  · intro m hmx hmy
    have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inl m)) (e (.inl a)))) = A.neighborFinset m := by
      ext a
      simp only [mem_filter,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      exact and_iff_left_of_imp fun _ he => (Sym2.eq_iff.mp he).elim
        (fun he => hmx he.1) (fun he => hmy he.1)
    have hr : ((univ : Finset {n : N // n ≠ z}).filter (fun n => K.Adj (e (.inl m)) (e (.inr n)))) = ∅ := by
      ext a
      simp [hCross,hmx,hmy]
    rw [degree_through_equiv (K := K) e,card_filter_sum,hl,hr,card_empty,add_zero,SimpleGraph.card_neighborFinset_eq_degree]
  · intro n
    let f : {n : N // n ≠ z} ↪ N := Function.Embedding.subtype _
    have hr : ((univ : Finset {n : N // n ≠ z}).filter (fun a =>
        K.Adj (e (.inr n)) (e (.inr a)))).map f = (B.neighborFinset n.val).erase z := by
      ext a
      simp only [mem_erase,SimpleGraph.mem_neighborFinset]
      constructor
      · intro h
        obtain ⟨w,hw,rfl⟩ := mem_map.mp h
        exact ⟨w.property,(hRight n w).mp (mem_filter.mp hw).2⟩
      · intro h
        exact mem_map.mpr ⟨⟨a,h.1⟩,mem_filter.mpr ⟨mem_univ _,(hRight n _).mpr h.2⟩,rfl⟩
    rw [degree_through_equiv (K := K) e,card_filter_sum,← card_map f,hr]
    by_cases hn : B.Adj z n.val
    · by_cases hs : n.val ∈ S
      · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = {x} := by
          ext a
          simp only [mem_filter,mem_univ,true_and,mem_singleton,K.adj_comm (e (.inr n)),hCross,hn,hs,not_true_eq_false,and_false,or_false,and_true]
        rw [hl,card_singleton,card_erase_of_mem ((B.mem_neighborFinset n.val z).mpr hn.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        have hp : 0 < B.degree n.val :=
          card_pos.mpr ⟨z,(B.mem_neighborFinset n.val z).mpr hn.symm⟩
        omega
      · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = {y} := by
          ext a
          simp only [mem_filter,mem_univ,true_and,mem_singleton,K.adj_comm (e (.inr n)),hCross,hn,hs,and_false,not_false_eq_true,and_true,false_or]
        rw [hl,card_singleton,card_erase_of_mem ((B.mem_neighborFinset n.val z).mpr hn.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        have hp : 0 < B.degree n.val :=
          card_pos.mpr ⟨z,(B.mem_neighborFinset n.val z).mpr hn.symm⟩
        omega
    · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = ∅ := by
        ext a
        simp [K.adj_comm (e (.inr n)),hCross,hn]
      rw [hl,card_empty,zero_add,erase_eq_of_notMem (fun h => hn ((B.mem_neighborFinset n.val z).mp h).symm),
        SimpleGraph.card_neighborFinset_eq_degree]

lemma OreComposition.edge_count {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    K.edgeFinset.card + 1 = A.edgeFinset.card + B.edgeFinset.card := by
  classical
  let F (m : M) := K.degree (e (.inl m))
  let R (n : {n : N // n ≠ z}) := K.degree (e (.inr n))
  let Ls := (B.neighborFinset z).filter (fun n => n ∈ S)
  let Rs := (B.neighborFinset z).filter (fun n => n ∉ S)
  have ⟨hCount,hx,hy⟩ := h.degree_ends
  change Ls.card + Rs.card = B.degree z at hCount
  change F x = A.degree x - 1 + Ls.card at hx
  change F y = A.degree y - 1 + Rs.card at hy
  obtain ⟨hF,hR⟩ := h.other_degrees
  have rest : ∑ m ∈ (univ.erase x).erase y, F m =
      ∑ m ∈ (univ.erase x).erase y, A.degree m := by
    exact sum_congr rfl fun m hm => hF m
      (mem_erase.mp (mem_of_mem_erase hm)).1 (mem_erase.mp hm).1
  have addX (f : M → ℕ) := sum_erase_add univ f (mem_univ x)
  have addY (f : M → ℕ) := sum_erase_add (univ.erase x) f
    (mem_erase.mpr ⟨h.1.ne.symm,mem_univ y⟩)
  have posX : 0 < A.degree x := card_pos.mpr ⟨y,(A.mem_neighborFinset x y).mpr h.1⟩
  have posY : 0 < A.degree y := card_pos.mpr ⟨x,(A.mem_neighborFinset y x).mpr h.1.symm⟩
  have hASum : (∑ m, F m) + 2 = (∑ m, A.degree m) + B.degree z := by
    have h₁ := addX F
    have h₂ := addY F
    have h₃ := addX (fun m => A.degree m)
    have h₄ := addY (fun m => A.degree m)
    omega
  have hBSum : (∑ n, R n) + B.degree z = ∑ n, B.degree n := by
    rw [sum_congr rfl (fun n _ => hR n)]
    have hSub : ((univ : Finset N).subtype fun n => n ≠ z) =
        (univ : Finset {n : N // n ≠ z}) := by ext n; simp [n.property]
    have hErase : ((univ : Finset N).filter fun n => n ≠ z) = univ.erase z := by
      ext n
      simp
    have he := sum_subtype_eq_sum_filter (s := (univ : Finset N)) (p := fun n => n ≠ z)
      (fun n => B.degree n)
    rw [hSub,hErase] at he
    rw [he]
    exact sum_erase_add univ (fun n => B.degree n) (mem_univ z)
  have hKSum := Equiv.sum_comp e (fun w => K.degree w)
  rw [Fintype.sum_sum_type] at hKSum
  change (∑ m, F m) + (∑ n, R n) = ∑ w, K.degree w at hKSum
  have hKA := A.sum_degrees_eq_twice_card_edges
  have hKB := B.sum_degrees_eq_twice_card_edges
  have hKK := K.sum_degrees_eq_twice_card_edges
  omega

lemma FiveOre.degree_density {M : Type} [Fintype M] {A : SimpleGraph M} [DecidableRel A.Adj]
    (h : FiveOre A) : (9 : ℤ) * Fintype.card M - 4 * A.edgeFinset.card = 5 := by
  let P (U : Type) (J : SimpleGraph U) := ∀ [Fintype U] [DecidableRel J.Adj],
    (9 : ℤ) * Fintype.card U - 4 * J.edgeFinset.card = 5
  apply h P
  · intro W J hIso _ _
    obtain ⟨e⟩ := hIso
    have hv := Fintype.card_congr e.toEquiv
    have he := e.card_edgeFinset_eq
    rw [hv,he]
    decide
  · intro M N W A B K x y z S e hA hB hComp _ _
    classical
    let : Fintype M := Fintype.ofInjective (fun m => e (.inl m))
      (fun _ _ h => Sum.inl.inj (e.injective h))
    let : Fintype {n : N // n ≠ z} := Fintype.ofInjective (fun n => e (.inr n))
      (fun _ _ h => Sum.inr.inj (e.injective h))
    let : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    have hM := Fintype.card_congr e
    have hN := Fintype.card_congr (Equiv.optionSubtypeNe z)
    rw [Fintype.card_sum] at hM
    rw [Fintype.card_option] at hN
    have hE := hComp.edge_count
    have h₁ := hA
    have h₂ := hB
    omega

end

end BK

namespace BK

open Finset

instance : DecidableRel o5Graph.Adj :=
  fun a b => inferInstanceAs (Decidable (OreForm.o5.adjacent a b = true))

private lemma o5_degree (i : Fin 9) :
    o5Graph.degree i = if i.val < 2 then 5 else 4 := by
  revert i
  decide

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace O5Copy

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

lemma mem (h : O5Copy J S) (i : Fin 9) : (BK.O5Copy.vertices h) i ∈ S :=
  (congrArg ((BK.O5Copy.vertices h) i ∈ ·) (BK.O5Copy.vertexSet h)).mp (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

lemma exists_vertex (h : O5Copy J S) {v : V} (hv : v ∈ S) :
    ∃ i, (BK.O5Copy.vertices h) i = v := by
  obtain ⟨i,_,he⟩ := mem_map.mp ((BK.O5Copy.vertexSet h).symm ▸ hv)
  exact ⟨i,he⟩

lemma degree (h : O5Copy J S) (i : Fin 9) :
    (nb J S ((BK.O5Copy.vertices h) i)).card = if i.val < 2 then 5 else 4 := by
  have he : nb J S ((BK.O5Copy.vertices h) i) =
      (o5Graph.neighborFinset i).map (BK.O5Copy.vertices h) := by
    ext v
    rw [mem_nb, mem_map]
    constructor
    · rintro ⟨hv,hav⟩
      obtain ⟨j,rfl⟩ := h.exists_vertex hv
      exact ⟨j,(SimpleGraph.mem_neighborFinset _ _ _).mpr (((BK.O5Copy.adj h) _ _).mp hav),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨h.mem j,((BK.O5Copy.adj h) _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)⟩
  rw [he,card_map,SimpleGraph.card_neighborFinset_eq_degree]
  exact o5_degree i

end O5Copy

section Reduced

variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

end State

end Reduced

end BK

namespace BK

open Finset

private def o5DeletionColor (i j : Fin 9) : Fin 9 → Fin 4 :=
  fun v => (match min i.val j.val, max i.val j.val with
     | 0, 2 => (![0, 1, 0, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 3 => (![0, 1, 2, 0, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 4 => (![0, 1, 2, 3, 0, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 5 => (![0, 0, 1, 2, 3, 0, 1, 2, 3] : Fin 9 → Fin 4)
     | 0, 6 => (![0, 0, 1, 2, 3, 1, 0, 2, 3] : Fin 9 → Fin 4)
     | 1, 2 => (![0, 1, 1, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 3 => (![0, 1, 2, 1, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 4 => (![0, 1, 2, 3, 1, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 7 => (![0, 0, 1, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 0] : Fin 9 → Fin 4)
     | 2, 3 => (![0, 1, 2, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 2, 4 => (![0, 1, 2, 3, 2, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 3, 4 => (![0, 1, 2, 3, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 5, 6 => (![0, 0, 1, 2, 3, 1, 1, 2, 3] : Fin 9 → Fin 4)
     | 5, 7 => (![0, 0, 1, 2, 3, 1, 2, 1, 3] : Fin 9 → Fin 4)
     | 5, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 1] : Fin 9 → Fin 4)
     | 6, 7 => (![0, 0, 1, 2, 3, 1, 2, 2, 3] : Fin 9 → Fin 4)
     | 6, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 2] : Fin 9 → Fin 4)
     | 7, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 3] : Fin 9 → Fin 4)
     | _, _ => fun _ => 0) v

private lemma o5DeletionValid :
    ∀ i j : Fin 9, o5Graph.Adj i j → ∀ u v : Fin 9,
      o5Graph.Adj u v → s(u,v) ≠ s(i,j) → o5DeletionColor i j u ≠ o5DeletionColor i j v := by
  decide +kernel

private lemma o5Contacts :
    (∀ i j : Fin 9, i.val < 5 → j.val < 5 → i ≠ j → s(i,j) ≠ s(0,1) → o5Graph.Adj i j) ∧
    (∀ j : Fin 9, 5 ≤ j.val → o5Graph.Adj 0 j ∨ o5Graph.Adj 1 j) ∧
    (∀ i : Fin 9, ∃ j : Fin 9, o5Graph.Adj i j) := by decide +kernel

private lemma colors_card_bound {C : Finset (Fin 9)} {d : Fin 9 → Fin 4}
    (hinj : Set.InjOn d C) : C.card ≤ 4 := by
  rw [← card_image_of_injOn hinj]
  exact (card_le_univ _).trans (Fintype.card_fin 4).le

private lemma o5_not_color (d : Fin 9 → Fin 4) : ¬ PC o5Graph univ d := by
  intro h
  have hcol {i j : Fin 9} (ha : o5Graph.Adj i j) : d i ≠ d j := h _ (mem_univ _) _ (mem_univ _) ha
  have he : d 0 = d 1 := by
    by_contra hne
    have hc : Set.InjOn d ({0,1,2,3,4} : Finset (Fin 9)) := by
      intro i hi j hj hd
      by_contra hij
      have hs : ∀ i : Fin 9, i ∈ ({0,1,2,3,4} : Finset (Fin 9)) → i.val < 5 := by decide
      have hi' := hs i hi
      have hj' := hs j hj
      by_cases e : s(i,j) = s((0 : Fin 9),1)
      · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hne hd
        · exact hne hd.symm
      · exact hcol (o5Contacts.1 i j hi' hj' hij e) hd
    have hc' := colors_card_bound hc
    exact (by decide : ¬ ({0,1,2,3,4} : Finset (Fin 9)).card ≤ 4) hc'
  have bad : Set.InjOn d ({0,5,6,7,8} : Finset (Fin 9)) := by
    intro i hi j hj hd
    have hFin : ∀ i : Fin 9, i ∈ ({0,5,6,7,8} : Finset (Fin 9)) → i = 0 ∨ 5 ≤ i.val := by decide
    have highColor (b : Fin 9) (hb : 5 ≤ b.val) : d 0 ≠ d b := by
      rcases o5Contacts.2.1 b hb with h0 | h1
      · exact hcol h0
      · rw [he]; exact hcol h1
    rcases hFin i hi with rfl | hi' <;> rcases hFin j hj with rfl | hj'
    · rfl
    · exact (highColor j hj' hd).elim
    · exact (highColor i hi' hd.symm).elim
    · by_contra hn
      exact hcol (by
        have hh : ∀ i j : Fin 9, 5 ≤ i.val → 5 ≤ j.val → i ≠ j → o5Graph.Adj i j := by decide
        exact hh _ _ hi' hj' hn) hd
  exact (by decide : ¬ ({0,5,6,7,8} : Finset (Fin 9)).card ≤ 4) (colors_card_bound bad)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}

/-- Every copy of `O₅` is 5-critical. -/
lemma O5Copy.critical (h : O5Copy G S) : Critical4 G S := by
  classical
  let e : Fin 9 ≃ (S : Set V) := Equiv.ofBijective (fun i => ⟨(BK.O5Copy.vertices h) i,h.mem i⟩)
    ⟨fun _ _ he => (BK.O5Copy.vertices h).injective (congrArg Subtype.val he),fun v => by
      obtain ⟨i,hi⟩ := h.exists_vertex v.property
      exact ⟨i,Subtype.ext hi⟩⟩
  let lift (c : Fin 9 → Fin 4) (v : V) : Fin 4 :=
    if hv : v ∈ S then c (e.symm ⟨v,hv⟩) else 0
  have lift_at (c : Fin 9 → Fin 4) (i : Fin 9) : lift c ((BK.O5Copy.vertices h) i) = c i := by
    change (if hv : (e i).val ∈ S then c (e.symm ⟨(e i).val,hv⟩) else 0) = c i
    rw [dif_pos (show (e i).val ∈ S from (e i).property)]
    change c (e.symm (e i)) = c i
    rw [e.symm_apply_apply]
  refine (BK.Critical4.mk (?_) (?_) (?_))
  · intro c hc
    exact o5_not_color (c ∘ (BK.O5Copy.vertices h)) fun i _ j _ ha =>
      hc _ (h.mem i) _ (h.mem j) (((BK.O5Copy.adj h) _ _).mpr ha)
  · intro A hA hne
    obtain ⟨a,ha,hna⟩ := not_subset.mp (fun he => hne (Subset.antisymm hA he))
    obtain ⟨i,rfl⟩ := h.exists_vertex ha
    obtain ⟨j,hij⟩ := o5Contacts.2.2 i
    refine ⟨lift (o5DeletionColor i j),?_⟩
    intro u hu v hv hadj
    obtain ⟨m,rfl⟩ := h.exists_vertex (hA hu)
    obtain ⟨n,rfl⟩ := h.exists_vertex (hA hv)
    rw [lift_at,lift_at]
    refine o5DeletionValid i j hij m n (((BK.O5Copy.adj h) _ _).mp hadj) ?_
    rintro hh
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hna hu
    · exact hna hv
  · rintro K hKG ⟨u,hu,v,hv,hadj,hnot⟩
    obtain ⟨i,rfl⟩ := h.exists_vertex hu
    obtain ⟨j,rfl⟩ := h.exists_vertex hv
    refine ⟨lift (o5DeletionColor i j),?_⟩
    intro u hu v hv hK
    obtain ⟨m,rfl⟩ := h.exists_vertex hu
    obtain ⟨n,rfl⟩ := h.exists_vertex hv
    rw [lift_at,lift_at]
    refine o5DeletionValid _ _ (((BK.O5Copy.adj h) _ _).mp hadj) _ _ (((BK.O5Copy.adj h) _ _).mp (hKG hK)) ?_
    intro hh
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hnot hK
    · exact hnot hK.symm

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

end BK

namespace BK

open Finset
open scoped BigOperators Classical

variable {α : Type} [DecidableEq α]

section Representatives

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end Representatives
end BK

namespace BK

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ExposureShape

variable {T I P R : Finset V} {x y z : V}

end ExposureShape

end BK

namespace BK

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma crossMem {W : Finset V} {P : Finset (Finset V)} (hP : Packing G W P)
    {A : Finset V} (hA : A ∈ P) {u v : V}
    (hu : u ∈ A) (hv : v ∈ W) (hvA : v ∉ A) (he : G.Adj u v) :
    s(u,v) ∈ packingCrossEdges G W P := by
  refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨he,hP.inside A hA hu,hv⟩,?_⟩
  intro hf
  rcases mem_union.mp hf with hf | hf
  · exact (mem_sdiff.mp (mem_inducedEdges.mp hf).2.1).2 (mem_covered.mpr ⟨A,hA,hu⟩)
  · obtain ⟨B,hB,hE⟩ := mem_biUnion.mp hf
    obtain ⟨_,huB,hvB⟩ := mem_inducedEdges.mp hE
    have hne : A ≠ B := fun h => hvA (h.symm ▸ hvB)
    exact disjoint_left.mp (hP.disjoint A hA B hB hne) hu huB

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma replacementInfo (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (h : s.DirectReplacement t x y) :
    t.left = insert y (s.left.erase x) ∧ t.right = insert x (s.right.erase y) ∧
      y ∈ s.right ∧ t.Primary ∧ t.ReleasableLeft y ∧ y ∈ t.left := by
  obtain ⟨r, he, hv, ho, ht⟩ := h.exchange
  have hy : y ∈ s.right := he.occupied
  have hne : x ≠ y := fun e => disjoint_left.mp s.sepSides h.occupied (e.symm ▸ hy)
  have hl : t.left = insert y (s.left.erase x) := by
    rw [ht]
    change insert y r.right = _
    rw [he.right_eq]
    rfl
  have hr : t.right = insert x (s.right.erase y) := by
    rw [ht]
    change r.left = _
    rw [he.left_eq]
    change (insert x s.right).erase y = _
    ext a
    simp only [mem_insert,mem_erase]
    exact ⟨fun ⟨hn,ha⟩ => ha.imp id (fun ha => ⟨hn,ha⟩),
      fun h' => h'.elim (fun e => ⟨fun e' => hne (e.symm.trans e'),Or.inl e⟩)
        (fun ⟨hn,ha⟩ => ⟨hn,Or.inr ha⟩)⟩
  have hp := primary_swap (primary_vacate hs h.occupied h.releasable)
  have hprim := primary_swap (he.primary hp)
  have hfill := open_fill hG hprim hv ho
  have htp : t.Primary := ht.symm ▸ hfill.2.2
  have hn : y ∉ r.swap.left := fun h => disjoint_left.mp r.swap.sepLeft h hv
  have hval := le_antisymm (hprim t) (htp r.swap)
  conv at hval => rhs; rw [ht]
  change alpha G r.swap.left + alpha G r.swap.right + 5 * r.swap.vacancies.card =
    alpha G (insert y r.swap.left) + alpha G r.swap.right + 5 * (r.swap.vacancies.erase y).card at hval
  rw [card_erase_of_mem hv] at hval
  have hpos := card_pos.mpr ⟨y,hv⟩
  have hRel : t.ReleasableLeft y := by
    rw [ht]
    change (alpha G (insert y r.swap.left) : ℤ) - alpha G ((insert y r.swap.left).erase y) = 5
    rw [erase_insert hn]
    omega
  exact ⟨hl,hr,hy,htp,hRel,hl.symm ▸ mem_insert_self _ _⟩

private lemma redSupport (hG : Host G) {s : State G} (hs : s.Primary) {x : V}
    (hxX : x ∈ s.left) (hx : s.ReleasableLeft x) : nb G s.right x ∈ red G s.right := by
  let p := (s.vacateLeft hxX).swap
  have hp := primary_swap (primary_vacate hs hxX hx)
  have hxv : x ∈ p.vacancies := mem_insert_self _ _
  have hQ := (releasable_support hG hs hxX hx).2.2.2.1
  have hn : x ∉ nb G s.right x := fun h => (mem_nb.mp h).2.ne rfl
  have hf : Five G (insert x (nb G s.right x)) :=
    ⟨hQ.1.insert (fun _ hv _ => (mem_nb.mp hv).2),by rw [card_insert_of_notMem hn,hQ.2]⟩
  have ht := (l34_four hG hp hxv hf (insert_subset_insert _ (nb_sub _ _)) hQ.2).2.1
  rwa [erase_insert hn] at ht

private lemma redResidual {Y : Finset V} {Q : Finset (Finset V)} (hQ : Q ⊆ red G Y) :
    red G Y = Q ∪ red G (unpacked Y Q) := by
  let D := red G Y \ Q
  have hR := red_packing (G := G) Y
  have hD := hR.residual hQ
  have he : Q ∪ D = red G Y := union_sdiff_of_subset hQ
  have h1 := ((hR.sub hQ).union_residual hD).2
  rw [he,red_maximizes] at h1
  have h2 := (hR.sub hQ).union_residual (red_packing (G := G) (unpacked Y Q))
  rw [red_maximizes] at h2
  have hle := packValue_le_alpha h2.1
  rw [h2.2,h1] at hle
  change alpha G (unpacked Y Q) + 7 * Q.card ≤ packValue G (unpacked Y Q) D + 7 * Q.card at hle
  have heD : packValue G (unpacked Y Q) D = alpha G (unpacked Y Q) :=
    le_antisymm (packValue_le_alpha hD) (by omega)
  have heA : alpha G Y = alpha G (unpacked Y Q) + 7 * Q.card := by rw [h1,heD]
  have hh := (feasible_of_maximizing h2.1 (h2.2.trans heA.symm)).subset_red
  have hh' := (feasible_of_maximizing hD heD).subset_red
  exact Subset.antisymm (he ▸ union_subset_union Subset.rfl hh') hh

lemma replacement_opposite (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (h : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x) :
    ordinary G t.right = ordinary G s.right ∧
      (red G t.right).card = (red G s.right).card := by
  obtain ⟨hl,hr,hy,htp,hRel,hyL⟩ := replacementInfo hG hs h
  let Q := nb G s.right x
  let Q' := nb G t.right y
  have hQ := (releasable_support hG hs h.occupied h.releasable).2.2.2.1
  have hQ' := (releasable_support hG htp hyL hRel).2.2.2.1
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hQeq : Q' = insert x (Q.erase y) := by
    apply (eq_of_subset_of_card_le _ (show (nb G t.right y).card ≤
      (insert x (Q.erase y)).card by
      rw [hQ'.2,card_insert_of_notMem (fun h => hxQ (mem_of_mem_erase h)),
        card_erase_of_mem hyQ,hQ.2])).symm
    intro a ha
    rw [hr]
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_nb.mpr ⟨mem_insert_self _ _,(mem_nb.mp hyQ).2.symm⟩
    · obtain ⟨hay,haQ⟩ := mem_erase.mp ha
      exact mem_nb.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hay,(mem_nb.mp haQ).1⟩),
        hQ.1 _ hyQ _ haQ hay.symm⟩
  have hUn : t.right \ Q' = s.right \ Q := by
    rw [hr,hQeq]
    ext v
    simp only [mem_sdiff,mem_insert,mem_erase]
    have hh : v = y → v ∈ Q := fun e => e.symm ▸ hyQ
    have hxs : v ∈ s.right → v ≠ x :=
      fun hv he => disjoint_left.mp s.sepSides h.occupied (he ▸ hv)
    tauto
  have hOld : red G s.right = insert Q (red G (s.right \ Q)) := by
    simpa [unpacked,covered] using
      redResidual (singleton_subset_iff.mpr (redSupport hG hs h.occupied h.releasable))
  have hNew : red G t.right = insert Q' (red G (s.right \ Q)) := by
    rw [← hUn]
    simpa [unpacked,covered] using redResidual (singleton_subset_iff.mpr (redSupport hG htp hyL hRel))
  have hcov {P : Finset (Finset V)} {B : Finset V} {v : V} :
      v ∈ covered (insert B P) ↔ v ∈ B ∨ v ∈ covered P := by
    simp only [mem_covered,mem_insert]
    constructor
    · rintro ⟨D,rfl | hD,hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨D,hD,hv⟩
    · rintro (hv | ⟨D,hD,hv⟩)
      · exact ⟨B,Or.inl rfl,hv⟩
      · exact ⟨D,Or.inr hD,hv⟩
  have hNo {Y B : Finset V} (hB : Pack G B) : B ∉ red G (Y \ B) := by
    intro he
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by rw [hB.2]; decide)
    exact (mem_sdiff.mp ((red_packing (G := G) (Y \ B)).inside _ he hb)).2 hb
  constructor
  · unfold ordinary unpacked
    rw [hOld,hNew]
    ext v
    simp only [mem_sdiff,hcov]
    have he := congrArg (v ∈ ·) hUn
    simp only [mem_sdiff] at he
    tauto
  · rw [hOld,hNew,card_insert_of_notMem (hNo hQ),
      card_insert_of_notMem (show Q' ∉ red G (s.right \ Q) from hUn ▸ hNo hQ')]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace DeletionPair

variable {Z C C' : Finset V} {x y : V}

end DeletionPair

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace O5Copy

end O5Copy

namespace O5Dynamics

end O5Dynamics

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma tree_erase {Y C : Finset V} {x : V} (hC : TreeComponent G Y C)
    (hx : x ∉ C) : TreeComponent G (Y.erase x) C :=
  ⟨fun _ hv => mem_erase.mpr ⟨fun he => hx (he ▸ hv),hC.1 hv⟩,hC.2.1,
    hC.2.2.mono Subset.rfl (sdiff_subset_sdiff_left _ (erase_subset _ _))⟩

private lemma tree_add {Y C : Finset V} {x : V} (hC : TreeComponent G Y C)
    (hx : nb G C x = ∅) : TreeComponent G (insert x Y) C := by
  refine ⟨hC.1.trans (subset_insert _ _),hC.2.1,?_⟩
  intro u hu v hv huv
  obtain ⟨hv,hvC⟩ := mem_sdiff.mp hv
  rcases mem_insert.mp hv with rfl | hv
  · exact notMem_empty _ (hx ▸ mem_nb.mpr ⟨hu,huv.symm⟩)
  · exact hC.2.2 u hu v (mem_sdiff.mpr ⟨hv,hvC⟩) huv

private lemma tree_ordinary_miss {Y C : Finset V} {v : V} (hC : TreeComponent G Y C)
    (hv : v ∈ ordinary G Y) : v ∉ C := by
  intro hvC
  obtain ⟨P,hP,hcov⟩ := tree_component_red hC
  exact (mem_sdiff.mp hv).2 (covered_mono hP (hcov.symm ▸ hvC))

/-- The tree components left by deletion that have an edge to the deleted vertex. -/
noncomputable def touchingTrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (v : V) : Finset (Finset V) := by
  classical
  exact (treeComponents G (Y.erase v)).filter fun C => (nb G C v).Nonempty

private lemma trees_missed_after_deletion {Y : Finset V} {v : V} (hv : v ∈ Y) :
    (treeComponents G (Y.erase v)).filter (fun C => nb G C v = ∅) =
      (treeComponents G Y).filter (fun C => v ∉ C) := by
  ext C
  rw [mem_filter,mem_filter,mem_treeComponents,mem_treeComponents]
  constructor
  · rintro ⟨hC,hN⟩
    have h := tree_add hC hN
    rw [insert_erase hv] at h
    exact ⟨h,fun he => notMem_erase _ _ (hC.1 he)⟩
  · rintro ⟨hC,hvC⟩
    refine ⟨tree_erase hC hvC,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro u hu
    obtain ⟨huC,hvu⟩ := mem_nb.mp hu
    exact hC.2.2 _ huC _ (mem_sdiff.mpr ⟨hv,hvC⟩) hvu.symm

private lemma tree_count_balance {Y : Finset V} {v : V} (hv : v ∈ Y) :
    treeCount G (Y.erase v) + ((treeComponents G Y).filter (fun C => v ∈ C)).card =
      treeCount G Y + (touchingTrees G Y v).card := by
  classical
  have hold := card_filter_add_card_filter_not (s := treeComponents G Y) (p := fun C => v ∈ C)
  have hnew := card_filter_add_card_filter_not
    (s := treeComponents G (Y.erase v)) (p := fun C => nb G C v = ∅)
  rw [trees_missed_after_deletion hv] at hnew
  change _ + _ = treeCount G Y at hold
  change _ + _ = treeCount G (Y.erase v) at hnew
  have he : (treeComponents G (Y.erase v)).filter (fun C => ¬ nb G C v = ∅) =
      touchingTrees G Y v := by
    unfold touchingTrees
    ext C
    simp [nonempty_iff_ne_empty]
  rw [he] at hnew
  omega

/-- Section 7.1's tree test for a vertex with five contacts on its side. -/
theorem degree_five_tree_test (hG : Host G) {s : State G} (hs : s.Primary) {v : V}
    (hv : v ∈ s.left) (h5 : (nb G s.left v).card = 5) :
    s.ReleasableLeft v ↔ ∀ C, TreeComponent G (s.left.erase v) C → nb G C v = ∅ := by
  classical
  have hA := alpha_eq_edges_add_trees (G := G) s.left
  have hB := alpha_eq_edges_add_trees (G := G) (s.left.erase v)
  have hE := edgeCount_erase (G := G) s.left v hv
  have hT := tree_count_balance (G := G) hv
  have hM := State.side_marginal_le hs hv
  have hnt : (touchingTrees G s.left v).card = 0 ↔
      ∀ C, TreeComponent G (s.left.erase v) C → nb G C v = ∅ := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    simp only [touchingTrees,mem_filter,mem_treeComponents]
    exact ⟨fun h C hC => not_nonempty_iff_eq_empty.mp (fun hN => h C ⟨hC,hN⟩),
      fun h C hC => not_nonempty_iff_eq_empty.mpr (h C hC.1) hC.2⟩
  rw [← hnt]
  change marginal G s.left v = 5 ↔ _
  constructor
  · intro hR
    have hvO := (releasable_support hG hs hv hR).1
    have hzero : (treeComponents G s.left).filter (fun C => v ∈ C) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro C hC
      exact tree_ordinary_miss (mem_treeComponents.mp (mem_filter.mp hC).1)
        hvO (mem_filter.mp hC).2
    rw [hzero,card_empty,add_zero] at hT
    unfold marginal at hR
    omega
  · intro hzero
    unfold marginal at hM ⊢
    omega

lemma trial_common_side (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) :
    (t.left.erase w).erase y = (s.left.erase x).erase w := by
  obtain ⟨hL,_,hy,_,_,_⟩ := replacementInfo hG hs h
  have hyOld : y ∉ s.left.erase x := fun he =>
    disjoint_left.mp s.sepSides (mem_of_mem_erase he) hy
  rw [erase_right_comm, hL, erase_insert hyOld]

lemma trial_tree_avoiding_entrant (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hwy : w ≠ y)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hyC : y ∉ C) :
    TreeComponent G ((s.left.erase x).erase w) C ∧ nb G C y = ∅ := by
  refine ⟨trial_common_side hG hs h ▸ tree_erase hC hyC,?_⟩
  have hyL := (replacementInfo hG hs h).2.2.2.2.2
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvC,hadj⟩ := mem_nb.mp hv
  exact hC.2.2 v hvC y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwy.symm,hyL⟩,hyC⟩) hadj.symm

lemma trial_tree_entrant_contacts (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hw : w ∈ t.left)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hyC : y ∈ C) :
    ∃ P, Packing G C P ∧ unpacked C P = ∅ ∧
      (packingCrossEdges G C P).card + 1 = P.card ∧
      ∃ B ∈ P, y ∈ B ∧ (nb G (C \ B) y).card = if G.Adj y w then 1 else 2 := by
  obtain ⟨_,_,_,ht,hyR,hyL⟩ := replacementInfo hG hs h
  obtain ⟨P,hP,hFull,hCross⟩ := hC.2.1.2
  have hCov := eq_empty_iff_forall_notMem.mp hFull
  have hyP : y ∈ covered P := by
    by_contra hn
    exact hCov y (mem_sdiff.mpr ⟨hyC,hn⟩)
  obtain ⟨B,hB,hyB⟩ := mem_covered.mp hyP
  refine ⟨P,hP,hFull,hCross,B,hB,hyB,?_⟩
  have hy5 := (releasable_support hG ht hyL hyR).2.2.1
  have hBC := hP.inside _ hB
  have hI := nb_split (G := G) B C hBC y
  rw [nb_clq_card (hP.blocks B hB).1 hyB,(hP.blocks B hB).2] at hI
  have hN : nb G (t.left.erase w) y = nb G C y := by
    ext a
    simp only [mem_nb]
    refine ⟨fun ⟨ha,hadj⟩ => ⟨?_,hadj⟩,fun ⟨ha,hadj⟩ => ⟨hC.1 ha,hadj⟩⟩
    by_contra hn
    exact hC.2.2 y hyC a (mem_sdiff.mpr ⟨ha,hn⟩) hadj
  have hEr := nb_split (G := G) (t.left.erase w) t.left (erase_subset _ _) y
  have hDiff : t.left \ t.left.erase w = {w} := by
    ext a
    simp only [mem_sdiff,mem_erase,mem_singleton,not_and,not_not]
    have h : a = w → a ∈ t.left := fun e => e.symm ▸ hw
    tauto
  rw [hN,hDiff,hy5] at hEr
  by_cases hyw : G.Adj y w
  · have he : nb G {w} y = {w} := by ext a; by_cases he : a = w <;> simp [he,hyw]
    rw [he,card_singleton] at hEr
    simp only [if_pos hyw]
    omega
  · have he : nb G {w} y = ∅ := by ext a; by_cases he : a = w <;> simp [he,hyw]
    rw [he,card_empty] at hEr
    simp only [if_neg hyw]
    omega

section TreeCuts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

private lemma contactsCut {S A : Finset V} (hA : A ⊆ S) :
    (cutEdges J S A).card = contacts J A (S \ A) := by
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hA
  rw [← contact_edges_card (G := J) (disjoint_sdiff : Disjoint A (S \ A)),he]

private lemma sumCutCard {S : Finset V} {P : Finset (Finset V)}
    {E : Finset (Sym2 V)} (hE : ∀ A ∈ P, cutEdges J S A ⊆ E) :
    ∑ A ∈ P, (cutEdges J S A).card =
      ∑ e ∈ E, (P.filter fun A => e ∈ cutEdges J S A).card := by
  calc
    _ = ∑ A ∈ P, ∑ e ∈ E, if e ∈ cutEdges J S A then 1 else 0 := by
      apply sum_congr rfl
      intro A ha
      rw [← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_one,
        filter_mem_eq_inter,inter_eq_right.mpr (hE A ha)]
    _ = ∑ e ∈ E, ∑ A ∈ P, if e ∈ cutEdges J S A then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_one]

private lemma cutCountUpper {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) (e : Sym2 V) :
    (P.filter fun A => e ∈ cutEdges J S A).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have one (w : V) : (P.filter fun B => w ∈ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha,hwA⟩ := mem_filter.mp ha
      obtain ⟨hb,hwB⟩ := mem_filter.mp hb
      by_contra hne
      exact disjoint_left.mp (hP A ha B hb hne) hwA hwB
    have hsub : (P.filter fun A => s(u,v) ∈ cutEdges J S A) ⊆
        (P.filter fun A => u ∈ A) ∪ (P.filter fun A => v ∈ A) := by
      intro B hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      rcases (mem_cutEdges.mp he).2.2 with he | he
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,he.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,he.1⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hu := one u
    have hv := one v
    omega

private lemma cutStarCount {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    {x b : V} (hx : x ∉ covered P) :
    (P.filter fun A => s(x,b) ∈ cutEdges J S A).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  have hbA := ((mem_cutEdges.mp hea).2.2.resolve_left
    (fun he => hx (mem_covered.mpr ⟨A,ha,he.1⟩))).1
  have hbB := ((mem_cutEdges.mp heb).2.2.resolve_left
    (fun he => hx (mem_covered.mpr ⟨B,hb,he.1⟩))).1
  by_contra hn
  exact disjoint_left.mp (hP A ha B hb hn) hbA hbB

private lemma part_cut_highs {S A : Finset V} (hJ : Critical4 J S)
    (hA : A ⊆ S) (hNe : A.Nonempty) (h4 : A.card ≤ 4) :
    4 + (A.filter fun v => (nb J S v).card = 5).card ≤ (cutEdges J S A).card := by
  have hPos := card_pos.mpr hNe
  have hlb : 4 ≤ A.card * (5 - A.card) := by
    interval_cases h : A.card <;> decide
  apply (Nat.add_le_add_right hlb _).trans
  rw [contactsCut hA,contacts]
  have hsum := sum_le_sum (s := A) (fun v hv => show
      (5 - A.card) + (if (nb J S v).card = 5 then 1 else 0) ≤ (nb J (S \ A) v).card from by
    have hd := hJ.min_degree (hA hv)
    have hs := nb_split (G := J) A S hA v
    have he : nb J A v ⊆ A.erase v := fun _ h =>
      mem_erase.mpr ⟨(mem_nb.mp h).2.ne.symm,(mem_nb.mp h).1⟩
    have hc := card_le_card he
    rw [card_erase_of_mem hv] at hc
    split <;> omega)
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),← sum_filter,
    sum_const_nat (fun _ _ => rfl),Nat.mul_one] at hsum
  exact hsum

theorem l71_cut_bound {S T C : Finset V} {P : Finset (Finset V)}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hT : T ⊆ S) (hTC : T ⊆ C) (hTne : T.Nonempty)
    (hConn : ConnectedOn G C) (hP : Packing G C P) (hFull : unpacked C P = ∅)
    (hCross : (packingCrossEdges G C P).card + 1 = P.card) :
    let Q := P.filter fun B => (T ∩ B).Nonempty
    2 * Q.card + 2 + (T.filter fun v => (nb J S v).card = 5).card ≤
      (cutEdges J S T).card := by
  classical
  let Q := P.filter fun B => (T ∩ B).Nonempty
  let A := Q.image (fun B => T ∩ B)
  let E := packingCrossEdges G C P ∩ inducedEdges G (covered Q)
  let F := cutEdges J S T
  let High := fun v => (nb J S v).card = 5
  change 2 * Q.card + 2 + (T.filter High).card ≤ F.card
  have hQP : Q ⊆ P := filter_subset _ _
  have hCQ : T ⊆ covered Q := by
    intro v hv
    have hh : v ∈ covered P := by
      by_contra hn
      exact eq_empty_iff_forall_notMem.mp hFull v (mem_sdiff.mpr ⟨hTC hv,hn⟩)
    obtain ⟨B,hB,hvB⟩ := mem_covered.mp hh
    exact mem_covered.mpr ⟨B,mem_filter.mpr ⟨hB,⟨v,mem_inter.mpr ⟨hv,hvB⟩⟩⟩,hvB⟩
  have hQne : Q.Nonempty := by
    obtain ⟨v,hv⟩ := hTne
    obtain ⟨B,hB,_⟩ := mem_covered.mp (hCQ hv)
    exact ⟨B,hB⟩
  have hE := crossEdges_subtree_bound hConn hP hFull hCross hQP hQne
  change E.card + 1 ≤ Q.card at hE
  have hAcard : A.card = Q.card := by
    apply card_image_of_injOn
    intro X hx Y hy he
    by_contra hn
    obtain ⟨v,hv⟩ := (mem_filter.mp hx).2
    change T ∩ X = T ∩ Y at he
    exact disjoint_left.mp (hP.disjoint _ (hQP hx) _ (hQP hy) hn)
      (mem_inter.mp hv).2 (mem_inter.mp (he ▸ hv)).2
  have hAT {B : Finset V} (hB : B ∈ A) : B ⊆ T := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hB
    exact inter_subset_left
  have hAd : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y := by
    intro X hx Y hy hn
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    exact (hP.disjoint _ (hQP hX) _ (hQP hY)
      (fun he => hn (congrArg (T ∩ ·) he))).mono inter_subset_right inter_subset_right
  have hAH : A.biUnion (fun B => B.filter High) = T.filter High := by
    ext v
    simp only [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨B,hB,hv,hHigh⟩
      exact ⟨hAT hB hv,hHigh⟩
    · rintro ⟨hv,hHigh⟩
      obtain ⟨B,hB,hvB⟩ := mem_covered.mp (hCQ hv)
      exact ⟨T ∩ B,mem_image.mpr ⟨B,hB,rfl⟩,mem_inter.mpr ⟨hv,hvB⟩,hHigh⟩
  have hHighSum : ∑ B ∈ A, (B.filter High).card = (T.filter High).card := by
    rw [← hAH,card_biUnion]
    intro X hx Y hy hn
    exact (hAd X hx Y hy hn).mono (filter_subset _ _) (filter_subset _ _)
  have hLower : 4 * Q.card + (T.filter High).card ≤ ∑ B ∈ A, (cutEdges J S B).card := by
    have hh : (∑ B ∈ A, (4 + (B.filter High).card)) ≤
        ∑ B ∈ A, (cutEdges J S B).card := sum_le_sum (fun B hB => by
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
      have hs : (T ∩ X) ⊆ S := inter_subset_left.trans hT
      have hle : (T ∩ X).card ≤ 4 := (card_le_card inter_subset_right).trans
        ((hP.blocks _ (hQP hX)).2.le)
      exact part_cut_highs hJ hs (mem_filter.mp hX).2 hle)
    rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),Nat.mul_comm A.card,
      hAcard] at hh
    change 4 * Q.card + (∑ B ∈ A, (B.filter High).card) ≤ _ at hh
    rwa [hHighSum] at hh
  have hUpper : ∑ B ∈ A, (cutEdges J S B).card ≤ 2 * E.card + F.card := by
    have hCuts : ∀ B ∈ A, cutEdges J S B ⊆ E ∪ F := by
      intro B hB e he
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
        by_cases huT : u ∈ T
        · by_cases hvT : v ∈ T
          · have hL : s(u,v) ∈ packingCrossEdges G C P := by
              rcases hSep with ⟨huA,hvA⟩ | ⟨hvA,huA⟩
              · exact crossMem hP (hQP hX) (mem_inter.mp huA).2 (hTC hvT)
                  (fun he => hvA (mem_inter.mpr ⟨hvT,he⟩)) (hJG hAdj)
              · rw [Sym2.eq_swap]
                exact crossMem hP (hQP hX) (mem_inter.mp hvA).2 (hTC huT)
                  (fun he => huA (mem_inter.mpr ⟨huT,he⟩)) (hJG hAdj.symm)
            exact mem_union_left _ (mem_inter.mpr
              ⟨hL,mem_inducedEdges.mpr ⟨hJG hAdj,hCQ huT,hCQ hvT⟩⟩)
          · exact mem_union_right _ (mem_cutEdges.mpr ⟨hAdj,⟨hu,hv⟩,Or.inl ⟨huT,hvT⟩⟩)
        · have hvT : v ∈ T :=
            (mem_inter.mp (hSep.resolve_left (fun h => huT (mem_inter.mp h.1).1)).1).1
          exact mem_union_right _ (mem_cutEdges.mpr ⟨hAdj,⟨hu,hv⟩,Or.inr ⟨hvT,huT⟩⟩)
    rw [sumCutCard hCuts, ← sdiff_union_self_eq_union, sum_union disjoint_sdiff.symm]
    have hb1 := sum_le_sum (s := E \ F) (fun e _ => cutCountUpper (J := J) (S := S) hAd e)
    have hEF := card_le_card (sdiff_subset : E \ F ⊆ E)
    have hb2 : (∑ e ∈ F, (A.filter fun B => e ∈ cutEdges J S B).card) ≤ ∑ _e ∈ F, (1 : ℕ) := by
      apply sum_le_sum
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases (mem_cutEdges.mp he).2.2 with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · have hn : v ∉ covered A := fun hc => by
            obtain ⟨B,hB,hvB⟩ := mem_covered.mp hc
            exact hv (hAT hB hvB)
          simp only [Sym2.eq_swap (a := u) (b := v)]
          exact cutStarCount (J := J) (S := S) hAd hn
        · have hn : u ∉ covered A := fun hc => by
            obtain ⟨B,hB,huB⟩ := mem_covered.mp hc
            exact hu (hAT hB huB)
          exact cutStarCount (J := J) (S := S) hAd hn
    simp only [sum_const_nat (fun _ _ => rfl),Nat.mul_one] at hb1 hb2
    omega
  omega

end TreeCuts

section TrialContacts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

lemma l73_trial_contacts (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (hShare : s.SharesSupport)
    (hw : w ∈ s.left.erase x) (hwR : s.ReleasableLeft w) :
    w ∈ t.left ∧ (nb G t.left w).card = 5 ∧
      (G.Adj x w ↔ G.Adj y w) ∧
      nb G t.right w =
        if nb G s.right w = nb G s.right x then insert x ((nb G s.right w).erase y)
        else nb G s.right w := by
  obtain ⟨hl,hr,hy,_,_,_⟩ := replacementInfo hG hs hd
  obtain ⟨hne,hwL⟩ := mem_erase.mp hw
  have hEq : G.Adj x w ↔ nb G s.right w = nb G s.right x := by
    exact ⟨fun he => (hShare x w hd.occupied hwL hd.releasable hwR he).symm,
      fun he => l311_adj_of_shared hG hs hJ hJG hS hx hwL hne.symm hd.releasable hwR he.symm⟩
  have hYEq : G.Adj y w ↔ nb G s.right w = nb G s.right x := by
    constructor
    · intro he
      exact (releasable_support_disjoint hG hs hwL hd.occupied hwR hd.releasable).resolve_right
        (fun hh => disjoint_left.mp hh (mem_nb.mpr ⟨hy,he.symm⟩) hyQ)
    · intro he
      exact (mem_nb.mp (he.symm ▸ hyQ)).2.symm
  have hAdj := hEq.trans hYEq.symm
  have hyOld : y ∉ s.left.erase x := fun he =>
    disjoint_left.mp s.sepSides (mem_of_mem_erase he) hy
  have hxOld : x ∉ s.left.erase x := notMem_erase _ _
  have hCard (v : V) (hv : v ∉ s.left.erase x) :
      (nb G (insert v (s.left.erase x)) w).card =
        (nb G (s.left.erase x) w).card + (if G.Adj v w then 1 else 0) := by
    rw [nb_split (G := G) (s.left.erase x) (insert v (s.left.erase x)) (subset_insert _ _)]
    have he : insert v (s.left.erase x) \ s.left.erase x = {v} := by
      ext u
      simp only [mem_sdiff,mem_insert,mem_singleton]
      exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,fun h' => hv (h ▸ h')⟩⟩
    rw [he]
    by_cases ha : G.Adj v w
    · have he : nb G {v} w = {v} := by ext u; by_cases he : u = v <;> simp [he,ha.symm]
      rw [he,card_singleton,if_pos ha]
    · have ha' : ¬ G.Adj w v := fun h => ha h.symm
      have he : nb G {v} w = ∅ := by ext u; by_cases he : u = v <;> simp [he,ha']
      simp [he,ha]
  have hOld := (releasable_support hG hs hwL hwR).2.2.1
  have heL : insert x (s.left.erase x) = s.left := insert_erase hd.occupied
  have h5 : (nb G t.left w).card = 5 := by
    rw [← heL,hCard x hxOld] at hOld
    rw [hl,hCard y hyOld]
    by_cases he : G.Adj x w
    · simpa only [if_pos he,if_pos (hAdj.mp he)] using hOld
    · have hn : ¬ G.Adj y w := fun he' => he (hAdj.mpr he')
      simpa only [if_neg he,if_neg hn] using hOld
  refine ⟨hl.symm ▸ mem_insert_of_mem hw,h5,hAdj,?_⟩
  rw [hr]
  split
  · rename_i he
    have ha := (hEq.mpr he).symm
    ext v
    simp only [mem_nb,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl | hs,hadj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hs.1,hs.2,hadj⟩
    · rintro (rfl | ⟨hne,hs,hadj⟩)
      · exact ⟨Or.inl rfl,ha⟩
      · exact ⟨Or.inr ⟨hne,hs⟩,hadj⟩
  · rename_i he
    have hax := fun (hadj : G.Adj w x) => he (hEq.mp hadj.symm)
    have hay := fun (hadj : G.Adj w y) => he (hYEq.mp hadj.symm)
    ext v
    simp only [mem_nb,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_,hv⟩,hadj⟩
      · exact (hax hadj).elim
      · exact ⟨hv,hadj⟩
    · rintro ⟨hv,hadj⟩
      exact ⟨Or.inr ⟨fun e => hay (e ▸ hadj),hv⟩,hadj⟩

end TrialContacts

section Branches

private lemma connected_grow {A : Finset V} (hA : ConnectedOn G A)
    {v u : V} (hv : v ∉ A) (hu : u ∈ A) (hadj : G.Adj u v) :
    ConnectedOn G (insert v A) := by
  refine ⟨⟨v,mem_insert_self _ _⟩,?_⟩
  intro B hB hne hproper hAnti
  let D := B ∩ A
  have hDA : D ⊆ A := inter_subset_right
  have hcut : Anticomplete G D (A \ D) := fun a ha b hb hab =>
    hAnti a (mem_inter.mp ha).1 b
      (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hb).1,
        fun hb' => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨hb',(mem_sdiff.mp hb).1⟩)⟩) hab
  by_cases hd : D.Nonempty
  · have hEq : D = A := by by_contra hn; exact hA.2 D hDA hd hn hcut
    have haB : A ⊆ B := hEq ▸ inter_subset_left
    have hvB : v ∈ B := by
      by_contra hn
      exact hAnti _ (haB hu) _ (mem_sdiff.mpr ⟨mem_insert_self _ _,hn⟩) hadj
    exact hproper (Subset.antisymm hB (insert_subset hvB haB))
  · obtain ⟨b,hb⟩ := hne
    have hbv : b = v := (mem_insert.mp (hB hb)).resolve_right
      (fun he => hd ⟨b,mem_inter.mpr ⟨hb,he⟩⟩)
    have huB : u ∉ B := fun he => hd ⟨u,mem_inter.mpr ⟨he,hu⟩⟩
    exact hAnti v (hbv ▸ hb) u (mem_sdiff.mpr ⟨mem_insert_of_mem hu,huB⟩) hadj.symm

private lemma component_at (Y : Finset V) {v : V} (hv : v ∈ Y) :
    ∃ A ⊆ Y, v ∈ A ∧ ConnectedOn G A ∧ Anticomplete G A (Y \ A) := by
  classical
  let P : Finset (Finset V) := univ.filter (fun A => A ⊆ Y ∧ v ∈ A ∧ ConnectedOn G A)
  have hSingle : ConnectedOn G ({v} : Finset V) := by
    refine ⟨⟨v,mem_singleton_self _⟩,?_⟩
    intro B hB hne hn _
    obtain ⟨b,hb⟩ := hne
    have he : b = v := mem_singleton.mp (hB hb)
    exact hn (Subset.antisymm hB (singleton_subset_iff.mpr (he ▸ hb)))
  obtain ⟨A,hA,hMax⟩ := exists_max_image P card
    ⟨{v},mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mpr hv,mem_singleton_self _,hSingle⟩⟩
  obtain ⟨hAY,hvA,hConn⟩ := (mem_filter.mp hA).2
  refine ⟨A,hAY,hvA,hConn,?_⟩
  intro a ha b hb hab
  have hh := hMax (insert b A) (mem_filter.mpr ⟨mem_univ _,
    insert_subset (mem_sdiff.mp hb).1 hAY,mem_insert_of_mem hvA,
    connected_grow hConn (mem_sdiff.mp hb).2 ha hab⟩)
  rw [card_insert_of_notMem (mem_sdiff.mp hb).2] at hh
  omega

private lemma packed_connected_cross_lower {C : Finset V} {P : Finset (Finset V)}
    (hC : ConnectedOn G C) (hP : Packing G C P) (hFull : unpacked C P = ∅) :
    P.card ≤ (packingCrossEdges G C P).card + 1 := by
  have ht : (treeComponents G C).card ≤ 1 := by
    apply card_le_one.mpr
    have eq (A : Finset V) (ha : A ∈ treeComponents G C) : A = C := by
      have hh := mem_treeComponents.mp ha
      by_contra hn
      exact hC.2 A hh.1 hh.2.1.1.1 hn hh.2.2
    exact fun a ha b hb => (eq a ha).trans (eq b hb).symm
  have hB := packing_value_balance hP
  have hLe := packValue_le_alpha hP
  have hAlpha := alpha_eq_edges_add_trees (G := G) C
  change _ = edgeCount G C + (treeComponents G C).card at hAlpha
  unfold packValue at hB hLe
  rw [hFull] at hB hLe
  omega

lemma tree_branch_at {C B : Finset V} {P : Finset (Finset V)}
    (hConn : ConnectedOn G C) (hP : Packing G C P) (hFull : unpacked C P = ∅)
    (hCross : (packingCrossEdges G C P).card + 1 = P.card)
    (hB : B ∈ P) {u v : V} (hu : u ∈ B) (hv : v ∈ C \ B) (huv : G.Adj u v) :
    ∃ A, TreeComponent G (C \ B) A ∧ v ∈ A ∧
      (∀ a ∈ A, ∀ b ∈ B, G.Adj b a → a = v ∧ b = u) := by
  obtain ⟨A,hA,hvA,hAc,hAnti⟩ := component_at (G := G) (C \ B) hv
  let Q := P.filter fun D => (A ∩ D).Nonempty
  have hQP : Q ⊆ P := filter_subset _ _
  have hBQ : B ∉ Q := fun he => by
    obtain ⟨a,ha⟩ := (mem_filter.mp he).2
    exact (mem_sdiff.mp (hA (mem_inter.mp ha).1)).2 (mem_inter.mp ha).2
  have inside (D : Finset V) (hD : D ∈ Q) : D ⊆ A := by
    obtain ⟨a,ha⟩ := (mem_filter.mp hD).2
    obtain ⟨haA,haD⟩ := mem_inter.mp ha
    have hDX := hP.inside _ (hQP hD)
    have hDB := hP.disjoint _ (hQP hD) _ hB (fun he => hBQ (he ▸ hD))
    intro b hb
    by_contra hn
    exact hAnti a haA b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hDX hb,
      fun he => disjoint_left.mp hDB hb he⟩,hn⟩)
      ((hP.blocks _ (hQP hD)).1 a haD b hb (fun he => hn (he ▸ haA)))
  have hPacking : Packing G A Q := (BK.Packing.mk ((hP.sub hQP).blocks) (inside) ((hP.sub hQP).disjoint))
  have hCov : A = covered Q := by
    refine Subset.antisymm ?_ hPacking.covered_subset
    intro a ha
    have ah : a ∈ covered P := by
      by_contra hn
      exact eq_empty_iff_forall_notMem.mp hFull a (mem_sdiff.mpr ⟨(mem_sdiff.mp (hA ha)).1,hn⟩)
    obtain ⟨D,hD,haD⟩ := mem_covered.mp ah
    exact mem_covered.mpr ⟨D,mem_filter.mpr ⟨hD,⟨a,mem_inter.mpr ⟨ha,haD⟩⟩⟩,haD⟩
  have hFullA : unpacked A Q = ∅ := by unfold unpacked; simp [← hCov]
  let E := packingCrossEdges G A Q
  let S := insert B Q
  let F := packingCrossEdges G C P ∩ inducedEdges G (covered S)
  have hS : S ⊆ P := insert_subset hB hQP
  have hCard := crossEdges_subtree_bound hConn hP hFull hCross hS ⟨B,mem_insert_self _ _⟩
  change F.card + 1 ≤ S.card at hCard
  change _ ≤ (insert B Q).card at hCard
  rw [card_insert_of_notMem hBQ] at hCard
  have hE : E ⊆ F := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨he',hno⟩ := mem_sdiff.mp he
      obtain ⟨hab,ha,hb⟩ := mem_inducedEdges.mp he'
      have hcrossP : s(a,b) ∈ packingCrossEdges G C P := by
        obtain ⟨D,hD,haD⟩ := mem_covered.mp (hCov ▸ ha)
        exact crossMem hP (hQP hD) haD (mem_sdiff.mp (hA hb)).1
          (fun hbD => hno (mem_union_right _ (mem_biUnion.mpr
            ⟨D,hD,mem_inducedEdges.mpr ⟨hab,haD,hbD⟩⟩))) hab
      have hh : A ⊆ covered S := hCov ▸ covered_mono (subset_insert _ _)
      exact mem_inter.mpr ⟨hcrossP,mem_inducedEdges.mpr ⟨hab,hh ha,hh hb⟩⟩
  have outsideEdge {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj b a) :
      s(b,a) ∈ F ∧ s(b,a) ∉ E := by
    have haB := (mem_sdiff.mp (hA ha)).2
    have hbA : b ∉ A := fun he => (mem_sdiff.mp (hA he)).2 hb
    have hh : A ⊆ covered S := hCov ▸ covered_mono (subset_insert _ _)
    refine ⟨mem_inter.mpr ⟨crossMem hP hB hb (mem_sdiff.mp (hA ha)).1 haB hab,
      mem_inducedEdges.mpr ⟨hab,mem_covered.mpr ⟨B,mem_insert_self _ _,hb⟩,hh ha⟩⟩,?_⟩
    exact fun he => hbA (mem_inducedEdges.mp (mem_sdiff.mp he).1).2.1
  have huv' := outsideEdge hvA hu huv
  have hInc := card_le_card (insert_subset huv'.1 hE)
  rw [card_insert_of_notMem huv'.2] at hInc
  have hLo := packed_connected_cross_lower hAc hPacking hFullA
  change Q.card ≤ E.card + 1 at hLo
  have hExact : E.card + 1 = Q.card := by omega
  have hEqF : insert s(u,v) E = F := eq_of_subset_of_card_le (insert_subset huv'.1 hE)
    (by rw [card_insert_of_notMem huv'.2]; omega)
  refine ⟨A,⟨hA,⟨hAc,Q,hPacking,hFullA,hExact⟩,hAnti⟩,hvA,?_⟩
  intro a ha b hb hab
  have hh := outsideEdge ha hb hab
  have he := (mem_insert.mp (hEqF.symm ▸ hh.1)).resolve_right hh.2
  rcases Sym2.eq_iff.mp he with ⟨e1,e2⟩ | ⟨e1,_⟩
  · exact ⟨e2,e1⟩
  · exact ((mem_sdiff.mp hv).2 (e1 ▸ hb)).elim

theorem trial_tree_branches (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hw : w ∈ t.left)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hyC : y ∈ C) :
    ∃ B ⊆ C, y ∈ B ∧ (nb G (C \ B) y).card = (if G.Adj y w then 1 else 2) ∧
      ∀ v ∈ nb G (C \ B) y, ∃ A ⊆ C,
        TreeComponent G ((s.left.erase x).erase w) A ∧
        v ∈ A ∧ nb G A y = {v} ∧ (nb G A w).Nonempty := by
  have hyw : y ≠ w := (mem_erase.mp (hC.1 hyC)).1
  obtain ⟨P,hP,hFull,hCross,B,hB,hyB,hCount⟩ :=
    trial_tree_entrant_contacts hG hs h hw hC hyC
  refine ⟨B,hP.inside _ hB,hyB,hCount,?_⟩
  intro v hv
  obtain ⟨hvMem,hyv⟩ := mem_nb.mp hv
  obtain ⟨A,hA,hvA,hUnique⟩ := tree_branch_at hC.2.1.1 hP hFull hCross hB hyB hvMem hyv
  have hAC : A ⊆ C := hA.1.trans sdiff_subset
  have hN : nb G A y = {v} := by
    ext a
    simp only [mem_nb,mem_singleton]
    exact ⟨fun h => (hUnique a h.1 y hyB h.2).1,fun he => ⟨he.symm ▸ hvA,he.symm ▸ hyv⟩⟩
  let H := (t.left.erase w).erase y
  have hTree : TreeComponent G H A := by
    refine ⟨?_,hA.2.1,?_⟩
    · intro a ha
      exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp (hA.1 ha)).2 (he.symm ▸ hyB),
        hC.1 (hAC ha)⟩
    · intro a ha b hb hab
      obtain ⟨hb,hbA⟩ := mem_sdiff.mp hb
      obtain ⟨hby,hbW⟩ := mem_erase.mp hb
      by_cases hbC : b ∈ C
      · by_cases hbB : b ∈ B
        · exact hby (hUnique _ ha _ hbB hab.symm).2
        · exact hA.2.2 a ha b
            (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hbC,hbB⟩,hbA⟩) hab
      · exact hC.2.2 a (hAC ha) b (mem_sdiff.mpr ⟨hbW,hbC⟩) hab
  have hTouch : (nb G A w).Nonempty := by
    by_contra hn
    have hY : insert w H = t.left.erase y := by
      change insert w ((t.left.erase w).erase y) = _
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hyw.symm,hw⟩)]
    have hTree' := tree_add hTree (not_nonempty_iff_eq_empty.mp hn)
    rw [hY] at hTree'
    obtain ⟨_,_,_,ht,hyRel,hyL⟩ := replacementInfo hG hs h
    have hy5 := (releasable_support hG ht hyL hyRel).2.2.1
    have he := (degree_five_tree_test hG ht hyL hy5).mp hyRel A hTree'
    rw [hN] at he
    exact notMem_empty _ (he ▸ mem_singleton_self v)
  exact ⟨A,hAC,trial_common_side hG hs h ▸ hTree,hvA,hN,hTouch⟩

lemma trial_tree_test (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hw : w ∈ t.left) (hwy : w ≠ y)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hTouch : (nb G C w).Nonempty) :
    ∃ A ⊆ C, TreeComponent G ((s.left.erase x).erase w) A ∧
      (nb G A w).Nonempty ∧ (nb G A y).card ≤ 1 := by
  by_cases hy : y ∈ C
  · obtain ⟨B,_,_,hCard,hBranch⟩ := trial_tree_branches hG hs h hw hC hy
    have hp : 0 < (nb G (C \ B) y).card := by
      rw [hCard]
      split <;> decide
    obtain ⟨v,hv⟩ := card_pos.mp hp
    obtain ⟨A,hAC,hA,_,hN,hTouchA⟩ := hBranch v hv
    exact ⟨A,hAC,hA,hTouchA,by rw [hN,card_singleton]⟩
  · obtain ⟨hA,hN⟩ := trial_tree_avoiding_entrant hG hs h hwy hC hy
    exact ⟨C,Subset.rfl,hA,hTouch,by simp [hN]⟩

end Branches

section CriticalIntersection

variable {J : SimpleGraph V} [DecidableRel J.Adj]

private lemma critical_connected {S : Finset V} (hJ : Critical4 J S) : ConnectedOn J S := by
  refine ⟨hJ.nonempty,?_⟩
  intro A hA hNe hProper hAnti
  have h4 := hJ.cut_ge_four hA hNe hProper
  have he : cutEdges J S A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hadj,⟨ha,hb⟩,hs⟩ := mem_cutEdges.mp he
      exact hs.elim
        (fun h => hAnti _ h.1 _ (mem_sdiff.mpr ⟨hb,h.2⟩) hadj)
        (fun h => hAnti _ h.1 _ (mem_sdiff.mpr ⟨ha,h.2⟩) hadj.symm)
  rw [he,card_empty] at h4
  omega

private lemma connected_inside_component {T Y C : Finset V} (hJG : J ≤ G)
    (hC : TreeComponent G Y C) (hT : ConnectedOn J T) (hY : T ⊆ Y)
    (hNe : (T ∩ C).Nonempty) : T ⊆ C := by
  by_contra hn
  let A := T ∩ C
  have hProper : A ≠ T := fun he => hn (he ▸ inter_subset_right)
  apply hT.2 A inter_subset_left hNe hProper
  intro a ha b hb hab
  exact hC.2.2 a (mem_inter.mp ha).2 b
    (mem_sdiff.mpr ⟨hY (mem_sdiff.mp hb).1,fun he =>
      (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,he⟩)⟩) (hJG hab)

private lemma single_vertex_cut_le {S : Finset V} (v : V) :
    (cutEdges J S (S.erase v)).card ≤ (nb J S v).card := by
  have he : cutEdges J S (S.erase v) ⊆ (nb J S v).image (Sym2.mk v) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hadj,⟨ha,hb⟩,hs⟩ := mem_cutEdges.mp he
      rcases hs with hs | hs
      · have h : b = v := by
          by_contra hn
          exact hs.2 (mem_erase.mpr ⟨hn,hb⟩)
        subst b
        exact mem_image.mpr ⟨a,mem_nb.mpr ⟨ha,hadj.symm⟩,Sym2.eq_swap⟩
      · have h : a = v := by
          by_contra hn
          exact hs.2 (mem_erase.mpr ⟨hn,ha⟩)
        subst a
        exact mem_image.mpr ⟨b,mem_nb.mpr ⟨hb,hadj⟩,rfl⟩
  exact (card_le_card he).trans card_image_le

lemma l71_endpoints_mem (hG : Host G) {s : State G} (hs : s.Primary)
    {S C : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x w : V} (hC : TreeComponent G ((s.left.erase x).erase w) C)
    (hMeet : (S ∩ C).Nonempty) : x ∈ S ∧ w ∈ S := by
  have hS6 : 6 ≤ S.card := by
    have h5 := hJ.card_ge_five
    by_contra hn
    have hEq : S.card = 5 := by omega
    exact s.freeLeft S hS ⟨fun a ha b hb hne => hJG ((hJ.clique_of_card_five hEq) a ha b hb hne),hEq⟩
  have main {a b : V} (ha : a ∉ S)
      (hC : TreeComponent G ((s.left.erase a).erase b) C) : False := by
    let T := S.erase b
    have hTY : T ⊆ (s.left.erase a).erase b := by
      intro v hv
      obtain ⟨hne,hv⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨hne,mem_erase.mpr ⟨fun he => ha (he ▸ hv),hS hv⟩⟩
    have hTCon : ConnectedOn J T := by
      by_cases hb : b ∈ S
      · exact hJ.connected_erase hb
      · change ConnectedOn J (S.erase b)
        rw [erase_eq_of_notMem hb]
        exact critical_connected hJ
    have hTC : T ⊆ C := connected_inside_component hJG hC hTCon hTY (by
      obtain ⟨v,hv⟩ := hMeet
      exact ⟨v,mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hC.1 (mem_inter.mp hv).2)).1,
        (mem_inter.mp hv).1⟩,(mem_inter.mp hv).2⟩⟩)
    obtain ⟨hConn,P,hP,hFull,hCross⟩ := hC.2.1
    let Q := P.filter (fun B => (T ∩ B).Nonempty)
    have hsize : 5 ≤ T.card := by
      have he := pred_card_le_card_erase (s := S) (a := b)
      change 5 ≤ (S.erase b).card
      omega
    have hQ : 2 ≤ Q.card := by
      have hCover : T ⊆ covered Q := by
        intro v hv
        have h := eq_empty_iff_forall_notMem.mp hFull
        have hvP : v ∈ covered P := by
          by_contra hn
          exact h v (mem_sdiff.mpr ⟨hTC hv,hn⟩)
        obtain ⟨B,hB,hvB⟩ := mem_covered.mp hvP
        exact mem_covered.mpr ⟨B,mem_filter.mpr ⟨hB,⟨v,mem_inter.mpr ⟨hv,hvB⟩⟩⟩,hvB⟩
      by_contra hn
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨B,hB,_⟩ := mem_covered.mp (hCover hv)
      have hTB : T ⊆ B := by
        intro u hu
        obtain ⟨D,hD,huD⟩ := mem_covered.mp (hCover hu)
        exact card_le_one.mp (show Q.card ≤ 1 by omega) D hD B hB ▸ huD
      have hh := card_le_card hTB
      rw [(hP.blocks B (mem_filter.mp hB).1).2] at hh
      omega
    have hcut : (cutEdges J S T).card ≤ 5 := by
      by_cases hb : b ∈ S
      · exact (single_vertex_cut_le b).trans (s.critical_degrees hG hs hJ hJG hS hb).2.2.2.1
      · have hE : cutEdges J S T = ∅ := by
          change cutEdges J S (S.erase b) = _
          rw [erase_eq_of_notMem hb]
          simp [cutEdges]
        simp [hE]
    have hB := l71_cut_bound (T := T) hJ hJG (erase_subset _ _) hTC hTCon.1 hConn hP hFull hCross
    change 2 * Q.card + 2 + _ ≤ (cutEdges J S T).card at hB
    omega
  exact ⟨by by_contra h; exact main h hC,by by_contra h; exact main (b := x) h (by rwa [erase_right_comm])⟩

end CriticalIntersection

section Exclusion

variable {J : SimpleGraph V} [DecidableRel J.Adj]

end Exclusion

section Persistence

variable {J : SimpleGraph V} [DecidableRel J.Adj]

private lemma detachable_not_disjoint {S E D E' D' : Finset V} {x w : V}
    (hJ : Critical4 J S) (hd : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (h : Detachable J S x w E D) (h' : Detachable J S x w E' D') :
    ¬ Disjoint D D' := by
  intro hdDD
  have hD'E : D' ⊆ E := by
    intro v hv
    have hv' : v ∈ E ∪ D := (BK.PairSeparation.split (BK.Detachable.sep h)).symm ▸
      ((BK.PairSeparation.split (BK.Detachable.sep h')) ▸ mem_union_right _ hv : v ∈ (S.erase x).erase w)
    exact (mem_union.mp hv').resolve_right (fun he => disjoint_left.mp hdDD he hv)
  let T := E ∩ D'
  have hT : T = D' := inter_eq_right.mpr hD'E
  have hEcon := ((BK.Detachable.sep h).l310_components hJ hd).1
  have hEq : E = D' := by
    apply (eq_of_subset_of_card_le hD'E ?_).symm
    have hEqT : T = E := by
      by_contra hn
      have hNe : T.Nonempty := hT.symm ▸ (BK.PairSeparation.right_ne (BK.Detachable.sep h'))
      apply hEcon.2 T inter_subset_left hNe hn
      intro a ha b hb hab
      have hbN : b ∉ D' := fun he => (mem_sdiff.mp hb).2
        (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,he⟩)
      have hb' : b ∈ E' ∪ D' := (BK.PairSeparation.split (BK.Detachable.sep h')).symm ▸
        ((BK.PairSeparation.split (BK.Detachable.sep h)) ▸ mem_union_left _ (mem_sdiff.mp hb).1 : b ∈ (S.erase x).erase w)
      exact (BK.PairSeparation.noCross (BK.Detachable.sep h')) _ ((mem_union.mp hb').resolve_right hbN) _ (mem_inter.mp ha).2 hab.symm
    exact (congrArg card (hEqT.symm.trans hT)).le
  have hC := h.color_relations hJ
  have hC' := h'.color_relations hJ
  have h3 := ((BK.Detachable.sep h).l310_degrees hJ hd hC.1 hC.2).1
  have h2 := ((BK.Detachable.sep h').l310_degrees hJ hd hC'.1 hC'.2).2.2.1
  rw [hEq] at h3
  omega

theorem l73_of_tree_intersection (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (h5 : (nb J S x).card = 5) (hShare : s.SharesSupport)
    (hw : w ∈ s.left.erase x) (hwR : s.ReleasableLeft w)
    (hLocal : ∀ A, TreeComponent G ((s.left.erase x).erase w) A →
      (nb G A y).card ≤ 1 → (A ∩ S).Nonempty →
        ∃ E D, Detachable J S x w E D ∧ A ∩ S = D) :
    t.ReleasableLeft w ∨ ∃ E D, Detachable J S x w E D ∧ nb G D y = ∅ := by
  obtain ⟨hL,_,hyR,htP,hyRel,hyL⟩ := replacementInfo hG hs hd
  obtain ⟨hwL,hw5,hAdj,_⟩ := l73_trial_contacts hG hs hd hyQ hJ hJG hS hx hShare hw hwR
  have hwS := mem_of_mem_erase hw
  have hwy : w ≠ y := fun he => disjoint_left.mp s.sepSides hwS (he.symm ▸ hyR)
  have hwx := (mem_erase.mp hw).1
  have hContacts := ((s.critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 h5).2
  have hDeg : ∀ v ∈ S, (nb J S v).card ≤ 5 :=
    fun v hv => (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.1
  have hDet (A : Finset V) (hA : TreeComponent G ((s.left.erase x).erase w) A)
      (hAw : (nb G A w).Nonempty) (hAy : (nb G A y).card ≤ 1) :
      ∃ E D, Detachable J S x w E D ∧ A ∩ S = D := by
    have hxTouch : (nb G A x).Nonempty := by
      by_contra hn
      have hTree := tree_add hA (not_nonempty_iff_eq_empty.mp hn)
      have he : insert x ((s.left.erase x).erase w) = s.left.erase w := by
        rw [erase_right_comm,insert_erase
          (mem_erase.mpr ⟨hwx.symm,hd.occupied⟩)]
      rw [he] at hTree
      have hwFive := (releasable_support hG hs hwS hwR).2.2.1
      exact (not_nonempty_iff_eq_empty.mpr
        ((degree_five_tree_test hG hs hwS hwFive).mp hwR A hTree)) hAw
    obtain ⟨v,hv⟩ := hxTouch
    obtain ⟨hvA,hxv⟩ := mem_nb.mp hv
    have hvL : v ∈ s.left := mem_of_mem_erase (mem_of_mem_erase (hA.1 hvA))
    have hvS := (mem_nb.mp (hContacts.symm ▸ mem_nb.mpr ⟨hvL,hxv⟩)).1
    exact hLocal A hA hAy ⟨v,mem_inter.mpr ⟨hvA,hvS⟩⟩
  by_cases hRel : t.ReleasableLeft w
  · exact Or.inl hRel
  right
  have hn : ¬ (∀ C, TreeComponent G (t.left.erase w) C → nb G C w = ∅) :=
    fun he => hRel ((degree_five_tree_test hG htP hwL hw5).mpr he)
  push Not at hn
  obtain ⟨C,hC,hCw⟩ := hn
  have hTouch := hCw
  by_cases hyC : y ∈ C
  · obtain ⟨A,_,hA,hAw,hAy⟩ := trial_tree_test hG hs hd hwL hwy hC hTouch
    obtain ⟨E,D,hD,_⟩ := hDet A hA hAw hAy
    have hxw : ¬ G.Adj x w := by
      intro he
      have hJxw := (mem_nb.mp (hContacts.symm ▸ mem_nb.mpr ⟨hwS,he⟩)).2
      exact ((BK.Detachable.sep hD).l310_relations hJ).1 hJxw
    have hyw : ¬ G.Adj y w := fun he => hxw (hAdj.mpr he)
    obtain ⟨B,_,_,hBC,hBranch⟩ := trial_tree_branches hG hs hd hwL hC hyC
    rw [if_neg hyw] at hBC
    obtain ⟨a,b,hab,hEq⟩ := card_eq_two.mp hBC
    have ha : a ∈ nb G (C \ B) y := hEq.symm ▸ mem_insert_self _ _
    have hb : b ∈ nb G (C \ B) y := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨A,_,hA,haA,hNa,hTa⟩ := hBranch a ha
    obtain ⟨A',_,hA',hbA,hNb,hTb⟩ := hBranch b hb
    obtain ⟨E,D,hD,hAD⟩ := hDet A hA hTa (by rw [hNa,card_singleton])
    obtain ⟨E',D',hD',hAD'⟩ := hDet A' hA' hTb (by rw [hNb,card_singleton])
    have hne : A ≠ A' := by
      intro he
      rw [he,hNb] at hNa
      exact hab (singleton_injective hNa).symm
    have hDis := treeComponents_disjoint (G := G) (Y := (s.left.erase x).erase w)
      (mem_treeComponents.mpr hA) (mem_treeComponents.mpr hA') hne
    have hDis' : Disjoint D D' := by
      rw [← hAD,← hAD']
      exact hDis.mono inter_subset_left inter_subset_left
    exact (detachable_not_disjoint hJ hDeg hD hD' hDis').elim
  · obtain ⟨hA,hAy⟩ := trial_tree_avoiding_entrant hG hs hd hwy hC hyC
    obtain ⟨E,D,hD,he⟩ := hDet C hA hTouch (by rw [hAy,card_empty]; decide)
    have hSub : nb G D y ⊆ nb G C y := nb_mono (he ▸ inter_subset_left) _
    rw [hAy] at hSub
    exact ⟨E,D,hD,subset_empty.mp hSub⟩

end Persistence

section CommonContacts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

lemma l71_common_neighbors (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hw : w ∈ s.left.erase x) (hShare : s.SharesSupport)
    {S C : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hC : TreeComponent G ((s.left.erase x).erase w) C) :
    (C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v) ⊆ nb G C y := by
  intro v hv
  obtain ⟨hvCS,hxv,hwv⟩ := mem_filter.mp hv
  obtain ⟨hvC,hvS⟩ := mem_inter.mp hvCS
  obtain ⟨P,hP,hFull,_⟩ := hC.2.1.2
  have hvCov : v ∈ covered P := by
    by_contra hn
    exact eq_empty_iff_forall_notMem.mp hFull _ (mem_sdiff.mpr ⟨hvC,hn⟩)
  obtain ⟨B,hB,hvB⟩ := mem_covered.mp hvCov
  have hBX := (hP.inside _ hB).trans (hC.1.trans ((erase_subset _ _).trans (erase_subset _ _)))
  have hvOrd := hJ.subset_ordinary hJG hS hvS
  have hBO : B ⊆ ordinary G s.left := by
    intro u hu
    refine mem_sdiff.mpr ⟨hBX hu,?_⟩
    rintro huCov
    obtain ⟨A,hA,huA⟩ := mem_covered.mp huCov
    have he : B = A := by
      by_contra he
      exact disjoint_left.mp (red_isolated hA (hP.blocks _ hB) hBX he) huA hu
    exact (mem_sdiff.mp hvOrd).2 (mem_covered.mpr ⟨A,hA,he ▸ hvB⟩)
  have hxO := (releasable_support hG hs hd.occupied hd.releasable).1
  have hwX := mem_of_mem_erase hw
  have hNo (u : V) (hu : u ∈ B) :
      u ∈ (s.left.erase x).erase w := hC.1 (hP.inside _ hB hu)
  have hxB : x ∉ B := fun he => notMem_erase _ _ (mem_of_mem_erase (hNo _ he))
  have hwB : w ∉ B := fun he => notMem_erase _ _ (hNo _ he)
  let N := insert x (insert w (B.erase v))
  have hN5 : N.card = 5 := by
    rw [card_insert_of_notMem (fun he => (mem_insert.mp he).elim
      (mem_erase.mp hw).1.symm (fun e => hxB (mem_of_mem_erase e))),
      card_insert_of_notMem (fun he => hwB (mem_of_mem_erase he)),
      card_erase_of_mem hvB,(hP.blocks _ hB).2]
  have hN : N ⊆ nb G s.left v := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_nb.mpr ⟨hd.occupied,hxv.symm⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_nb.mpr ⟨hwX,hwv.symm⟩
    · exact mem_nb.mpr ⟨hBX (mem_of_mem_erase hu),(hP.blocks _ hB).1 _ hvB _
        (mem_of_mem_erase hu) (mem_erase.mp hu).1.symm⟩
  have hMeet : (S ∩ C).Nonempty := ⟨v,mem_inter.mpr ⟨hvS,hvC⟩⟩
  have hwO := hJ.subset_ordinary hJG hS (l71_endpoints_mem hG hs hJ hJG hS hC hMeet).2
  have hOrd : N ⊆ nb G (ordinary G s.left) v := by
    intro u hu
    have hadj := (mem_nb.mp (hN hu)).2
    refine mem_nb.mpr ⟨?_,hadj⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact hxO
    rcases mem_insert.mp hu with rfl | hu
    · exact hwO
    · exact hBO (mem_of_mem_erase hu)
  have hDeg := card_le_card hOrd
  rw [hN5] at hDeg
  have hProps := s.critical_degrees hG hs hJ hJG hS hvS
  have hRel := hProps.2.2.1 (by have := hProps.2.1.2; omega)
  have hEq := hShare x v hd.occupied (hS hvS) hd.releasable hRel hxv
  exact mem_nb.mpr ⟨hvC,(mem_nb.mp (hEq ▸ hyQ)).2.symm⟩

end CommonContacts
end BK

namespace BK

variable [HasOreCatalog]
open Finset State PairSeparation

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

private lemma l71_induced_degree {S : Finset V} (v : (S : Set V)) :
    (J.induce (S : Set V)).degree v = (nb J S v).card := by
  let f : (S : Set V) ↪ V := Function.Embedding.subtype _
  have he : ((J.induce (S : Set V)).neighborFinset v).map f = nb J S v := by
    ext w
    simp [f,mem_nb,and_comm]
  rw [← he, card_map]
  rfl

private lemma criticalInduce {S : Finset V} (h : Critical4 J S) :
    let K := J.induce (S : Set V)
    ¬ K.Colorable 4 ∧ ∀ T : K.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := by
  classical
  let K := J.induce (S : Set V)
  refine ⟨?_,?_⟩
  · rintro ⟨c⟩
    let f (v : V) : Fin 4 := if hv : v ∈ S then c ⟨v,hv⟩ else 0
    exact h.noColor f fun v hv w hw hAdj => by
      have hc := c.valid (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) hAdj
      simpa [f,hv,hw] using hc
  · intro T hT
    by_cases hs : T.verts = Set.univ
    swap
    · let A := S.filter (fun v => ∃ h : v ∈ S, (⟨v,h⟩ : (S : Set V)) ∈ T.verts)
      have hsub : A ⊆ S := filter_subset _ _
      have hne : A ≠ S := by
        intro e
        apply hs
        ext v
        have h : v.val ∈ A := e.symm ▸ v.property
        simpa [A] using (mem_filter.mp h).2
      obtain ⟨c,hc⟩ := h.vertexMinimal A hsub hne
      refine ⟨⟨fun v => c v.val.val,?_⟩⟩
      intro v w hAdj
      exact hc v.val.val (mem_filter.mpr ⟨v.val.property,⟨v.val.property,v.property⟩⟩)
        w.val.val (mem_filter.mpr ⟨w.val.property,⟨w.val.property,w.property⟩⟩) (T.adj_sub hAdj)
    have hm : ∃ x y, K.Adj x y ∧ ¬ T.Adj x y := by
      by_contra hn
      push Not at hn
      apply hT
      apply SimpleGraph.Subgraph.ext hs
      funext x y
      exact propext ⟨T.adj_sub,hn x y⟩
    obtain ⟨x,y,hxy,hny⟩ := hm
    let L := J.deleteEdges {s(x.val,y.val)}
    obtain ⟨c,hc⟩ := h.edgeMinimal L (SimpleGraph.deleteEdges_le _)
      ⟨x.val,x.property,y.val,y.property,hxy,fun he => (SimpleGraph.deleteEdges_adj.mp he).2 rfl⟩
    refine ⟨⟨fun v => c v.val.val,?_⟩⟩
    intro v w hAdj
    apply hc v.val.val v.val.property w.val.val w.val.property
    refine SimpleGraph.deleteEdges_adj.mpr ⟨T.adj_sub hAdj,?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨hv,hw⟩ | ⟨hv,hw⟩
    · have h₁ : v.val = x := Subtype.ext hv
      have h₂ : w.val = y := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj)
    · have h₁ : v.val = y := Subtype.ext hv
      have h₂ : w.val = x := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj.symm)

/-- The order bound (10), with parity, for a critical graph of maximum degree five. -/
lemma l71_order_bound (h1 : DensityH1) {S : Finset V} (hJ : Critical4 J S)
    (hDeg : ∀ v ∈ S, (nb J S v).card ≤ 5) :
    let H := S.filter (fun v => (nb J S v).card = 5)
    S.card ≤ 2 * H.card + 5 ∧ Even H.card := by
  classical
  let K := J.induce (S : Set V)
  let H := S.filter (fun v => (nb J S v).card = 5)
  have hMap : (highs K).map (Function.Embedding.subtype _) = H := by
    ext v
    simp only [mem_map, highs, H, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property, (l71_induced_degree u).symm.trans hu⟩
    · rintro ⟨hv,hd⟩
      exact ⟨⟨v,hv⟩, (l71_induced_degree ⟨v,hv⟩).trans hd, rfl⟩
  have hCard : (highs K).card = H.card := by rw [← hMap, card_map]
  have hmin (v : (S : Set V)) : 4 ≤ K.degree v :=
    by simpa only [K, l71_induced_degree (J := J)] using hJ.min_degree v.property
  have hmax (v : (S : Set V)) : K.degree v ≤ 5 :=
    by simpa only [K, l71_induced_degree (J := J)] using hDeg v v.property
  have hTotal := lows_card_add_highs_card K
  have hSize : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  refine ⟨?_,hCard ▸ (low_high_degree_sum K hmin hmax).2⟩
  change S.card ≤ 2 * H.card + 5
  by_cases ho : FiveOre K
  · have hOre := ho.degree_density
    have hId := degree_density_identity K hmin hmax
    omega
  · have hc := criticalInduce hJ
    have hD := non_ore_density K h1 hc.1 hc.2 ho hmin hmax
    omega

private lemma l71_parts_cover {C T : Finset V} {P : Finset (Finset V)}
    (hTC : T ⊆ C) (hFull : unpacked C P = ∅) :
    T ⊆ covered (P.filter fun B => (T ∩ B).Nonempty) := by
  intro v hv
  have hvP : v ∈ covered P := by
    by_contra hn
    exact eq_empty_iff_forall_notMem.mp hFull v (mem_sdiff.mpr ⟨hTC hv,hn⟩)
  obtain ⟨B,hB,hvB⟩ := mem_covered.mp hvP
  exact mem_covered.mpr ⟨B,mem_filter.mpr ⟨hB,⟨v,mem_inter.mpr ⟨hv,hvB⟩⟩⟩,hvB⟩

private lemma l71_parts_card {C T : Finset V} {P : Finset (Finset V)}
    (hTC : T ⊆ C) (hP : Packing G C P) (hFull : unpacked C P = ∅) :
    T.card ≤ 4 * (P.filter fun B => (T ∩ B).Nonempty).card := by
  let Q := P.filter fun B => (T ∩ B).Nonempty
  change T.card ≤ 4 * Q.card
  have hCover := card_le_card (l71_parts_cover hTC hFull)
  change T.card ≤ (covered Q).card at hCover
  have hSum : (covered Q).card = 4 * Q.card := by
    unfold covered
    rw [card_biUnion]
    · change ∑ B ∈ Q, B.card = _
      rw [sum_congr rfl (fun B hB => (hP.blocks B (mem_filter.mp hB).1).2)]
      simp only [sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
      rfl
    · intro A hA B hB hn
      exact hP.disjoint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hn
  omega

private lemma l71_inside_component {T Y C : Finset V} (hJG : J ≤ G)
    (hC : TreeComponent G Y C) (hT : ConnectedOn J T) (hY : T ⊆ Y)
    (hNe : (T ∩ C).Nonempty) : T ⊆ C := by
  by_contra hn
  apply hT.2 (T ∩ C) inter_subset_left hNe (fun he => hn (he ▸ inter_subset_right))
  intro a ha b hb hab
  exact hC.2.2 a (mem_inter.mp ha).2 b
    (mem_sdiff.mpr ⟨hY (mem_sdiff.mp hb).1,fun he =>
      (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,he⟩)⟩) (hJG hab)

private lemma l71_cut_pair_le {S T : Finset V} {x w : V}
    (hOut : ∀ v ∈ S \ T, v = x ∨ v = w ∨ Anticomplete J {v} T) :
    (cutEdges J S T).card ≤ (nb J T x).card + (nb J T w).card := by
  let A := (nb J T x).image (Sym2.mk x)
  let B := (nb J T w).image (Sym2.mk w)
  have hSub : cutEdges J S T ⊆ A ∪ B := by
    have edge {a b : V} (hab : J.Adj a b) (ha : a ∈ T) (hb : b ∈ S \ T) :
        s(b,a) ∈ A ∪ B := by
      rcases hOut b hb with rfl | rfl | hn
      · exact mem_union_left _ (mem_image.mpr ⟨a,mem_nb.mpr ⟨ha,hab.symm⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨a,mem_nb.mpr ⟨ha,hab.symm⟩,rfl⟩)
      · exact (hn b (mem_singleton_self b) a ha hab.symm).elim
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab,⟨ha,hb⟩,hs⟩ := mem_cutEdges.mp he
      rcases hs with hs | hs
      · rw [Sym2.eq_swap]
        exact edge hab hs.1 (mem_sdiff.mpr ⟨hb,hs.2⟩)
      · exact edge hab.symm hs.1 (mem_sdiff.mpr ⟨ha,hs.2⟩)
  exact ((card_le_card hSub).trans (card_union_le A B)).trans
    (Nat.add_le_add card_image_le card_image_le)

private lemma l71_split_mem {S E D : Finset V} {x w v : V}
    (hSep : PairSeparation J S x w E D) :
    v ∈ E ∪ D ↔ v ∈ S ∧ v ≠ x ∧ v ≠ w := by
  rw [(BK.PairSeparation.split hSep)]
  simp only [mem_erase]
  tauto

private lemma l71_cut_shore_le {S E D : Finset V} {x w : V}
    (hSep : PairSeparation J S x w E D) :
    (cutEdges J S E).card ≤ (nb J E x).card + (nb J E w).card := by
  apply l71_cut_pair_le
  intro v hv
  by_cases hx : v = x
  · exact Or.inl hx
  by_cases hw : v = w
  · exact Or.inr (Or.inl hw)
  have hvD := (mem_union.mp (l71_split_mem hSep |>.mpr ⟨(mem_sdiff.mp hv).1,hx,hw⟩))
    |>.resolve_left (mem_sdiff.mp hv).2
  exact Or.inr (Or.inr (fun a ha b hb hab =>
    (BK.PairSeparation.noCross hSep) b hb v hvD ((mem_singleton.mp ha) ▸ hab.symm)))

private lemma l71_flip_shores {S E D : Finset V} {x w : V}
    (h : PairSeparation J S x w E D) : PairSeparation J S x w D E :=
  (BK.PairSeparation.mk ((BK.PairSeparation.ne h)) ((BK.PairSeparation.hu h)) ((BK.PairSeparation.hv h)) ((BK.PairSeparation.right_ne h)) ((BK.PairSeparation.left_ne h)) (by rw [union_comm,(BK.PairSeparation.split h)]) ((BK.PairSeparation.disjoint h).symm) ((BK.PairSeparation.noCross h).symm))

lemma l71_separated (h1 : DensityH1) {S E D Y C : Finset V} {x w : V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hDeg : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hSep : PairSeparation J S x w E D)
    (heq : ∀ c : V → Fin 4, PC J (insert x (insert w E)) c → c x = c w)
    (hne : ∀ c : V → Fin 4, PC J (insert x (insert w D)) c → c x ≠ c w)
    (hY : (S.erase x).erase w ⊆ Y) (hCS : C ∩ S ⊆ (S.erase x).erase w)
    (hC : TreeComponent G Y C) (hMeet : (C ∩ S).Nonempty)
    (hCommon : ((C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v)).card ≤ 1) :
    Detachable J S x w E D ∧ C ∩ S = D := by
  classical
  have hSides := hSep.l310_components hJ hDeg
  obtain ⟨hEx,hEw,hDx,hDw,_,_⟩ := hSep.l310_degrees hJ hDeg heq hne
  obtain ⟨hc,P,hP,hFull,hCross⟩ := hC.2.1
  have hSubE : E ⊆ (S.erase x).erase w := fun v hv => (BK.PairSeparation.split hSep) ▸ mem_union_left D hv
  have hSubD : D ⊆ (S.erase x).erase w := fun v hv => (BK.PairSeparation.split hSep) ▸ mem_union_right E hv
  have hES : E ⊆ S := hSubE.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hDS : D ⊆ S := hSubD.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hNoE : ¬ (E ∩ C).Nonempty := by
    intro hEC
    have hECsub := l71_inside_component hJG hC hSides.1 (hSubE.trans hY) hEC
    let S' := insert x (insert w E)
    let K := J ⊔ SimpleGraph.edge x w
    let Q := P.filter fun B => (E ∩ B).Nonempty
    have hCmn : (nb J E x ∩ nb J E w).card ≤ 1 :=
      (card_le_card (show nb J E x ∩ nb J E w ⊆
        (C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v) from by
          intro v hv
          obtain ⟨hx,hw⟩ := mem_inter.mp hv
          obtain ⟨hvE,hx⟩ := mem_nb.mp hx
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hECsub hvE,hES hvE⟩,hJG hx,hJG (mem_nb.mp hw).2⟩)).trans hCommon
    have hUnion := card_union_add_card_inter (nb J E x) (nb J E w)
    have hUnionSub := card_le_card (union_subset (nb_sub E x) (nb_sub E w) :
        nb J E x ∪ nb J E w ⊆ E)
    have hPart := l71_parts_card hECsub hP hFull
    change E.card ≤ 4 * Q.card at hPart
    have hCut := (l71_cut_shore_le hSep).trans (show (nb J E x).card + (nb J E w).card ≤ 6 by omega)
    have hB := l71_cut_bound hJ hJG hES hECsub (BK.PairSeparation.left_ne hSep) hc hP hFull hCross
    change 2 * Q.card + 2 + (E.filter _).card ≤ _ at hB
    have hZero : (E.filter (fun v => (nb J S v).card = 5)).card = 0 := by omega
    have hK := hSep.l310_add_edge hJ heq hne
    have hMod := hSep.l310_modified_degrees hJ hDeg heq hne
    have hEq (v : V) (hv : v ∈ E) : nb K S' v = nb J S v := by
      have hOut := (l71_split_mem hSep).mp (mem_union_left _ hv)
      ext a
      simp only [mem_nb]
      constructor
      · rintro ⟨ha,hadj⟩
        have haS : a ∈ S := (mem_insert.mp ha).elim (fun h => h.symm ▸ (BK.PairSeparation.hu hSep))
          (fun h => (mem_insert.mp h).elim (fun e => e.symm ▸ (BK.PairSeparation.hv hSep)) (fun ha => hES ha))
        refine ⟨haS,hadj.resolve_right ?_⟩
        intro he
        rcases ((SimpleGraph.edge_adj x w v a).mp he).1 with he | he
        · exact hOut.2.1 he.1
        · exact hOut.2.2 he.1
      · rintro ⟨ha,hadj⟩
        refine ⟨?_,Or.inl hadj⟩
        by_cases hx : a = x
        · exact mem_insert.mpr (Or.inl hx)
        by_cases hw : a = w
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl hw)))
        exact mem_insert_of_mem (mem_insert_of_mem
          ((mem_union.mp ((l71_split_mem hSep).mpr ⟨ha,hx,hw⟩)).resolve_right
            (fun haD => (BK.PairSeparation.noCross hSep) v hv a haD hadj)))
    have hNoHigh : (S'.filter (fun v => (nb K S' v).card = 5)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv,h5⟩ := mem_filter.mp hv
      rcases mem_insert.mp hv with e | hv
      · rw [e] at h5
        have he := hMod.2.2.1
        change (nb K S' x).card = 4 at he
        omega
      rcases mem_insert.mp hv with e | hv
      · rw [e] at h5
        have he := hMod.2.2.2.1
        change (nb K S' w).card = 4 at he
        omega
      · rw [hEq v hv] at h5
        exact (eq_empty_iff_forall_notMem.mp (card_eq_zero.mp hZero)) v (mem_filter.mpr ⟨hv,h5⟩)
    have hOrder := (l71_order_bound h1 hK hMod.1).1
    change S'.card ≤ 2 * (S'.filter (fun v => (nb K S' v).card = 5)).card + 5 at hOrder
    have hSize : S'.card = E.card + 2 := by
      have hxE : x ∉ E := fun hv => ((l71_split_mem hSep).mp (mem_union_left _ hv)).2.1 rfl
      have hwE : w ∉ E := fun hv => ((l71_split_mem hSep).mp (mem_union_left _ hv)).2.2 rfl
      rw [card_insert_of_notMem (by simp [(BK.PairSeparation.ne hSep),hxE]),card_insert_of_notMem hwE]
    omega
  have hEq : C ∩ S = D := by
    have hSub : C ∩ S ⊆ D := by
      intro v hv
      have hV : v ∈ E ∪ D := (BK.PairSeparation.split hSep).symm ▸ hCS hv
      exact (mem_union.mp hV).resolve_left (fun hE => hNoE ⟨v,mem_inter.mpr ⟨hE,(mem_inter.mp hv).1⟩⟩)
    have hDC : (D ∩ C).Nonempty := by
      obtain ⟨v,hv⟩ := hMeet
      exact ⟨v,mem_inter.mpr ⟨hSub hv,(mem_inter.mp hv).1⟩⟩
    have hDCsub := l71_inside_component hJG hC hSides.2 (hSubD.trans hY) hDC
    exact hSub.antisymm (fun v hv => mem_inter.mpr ⟨hDCsub hv,hDS hv⟩)
  have hDC : D ⊆ C := fun v hv => (mem_inter.mp (hEq.symm ▸ hv)).1
  let Q := P.filter fun B => (D ∩ B).Nonempty
  have hPart := l71_parts_card hDC hP hFull
  change D.card ≤ 4 * Q.card at hPart
  have hCut := (l71_cut_shore_le (l71_flip_shores hSep)).trans
    (show (nb J D x).card + (nb J D w).card ≤ 4 by omega)
  have hB := l71_cut_bound hJ hJG hDS hDC (BK.PairSeparation.right_ne hSep) hc hP hFull hCross
  change 2 * Q.card + 2 + _ ≤ _ at hB
  have hK := hSep.l310_identify hJ hDeg heq hne
  have hKmin := hK.card_ge_five
  have hKsize : (insert x D).card = D.card + 1 :=
    card_insert_of_notMem (fun hv => ((l71_split_mem hSep).mp (mem_union_right _ hv)).2.1 rfl)
  have h4 : D.card = 4 := by omega
  have hClq := hK.clique_of_card_five (by omega)
  refine ⟨BK.Detachable.mk hSep ?_ h4, hEq⟩
  intro a ha b hb hab
  have hadj := hClq a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
  obtain ⟨_,p,_,q,_,hpq,hpa,hqb⟩ := hadj
  have original {u z : V} (hz : z ∈ D) (h : identifyAt x w u = z) : u = z := by
    by_cases hw : u = w
    · have hxz : x = z := by simpa [identifyAt,hw] using h
      exact (((l71_split_mem hSep).mp (mem_union_right _ hz)).2.1 hxz.symm).elim
    · simpa [identifyAt,hw] using h
  exact original ha hpa ▸ original hb hqb ▸ hpq

private lemma l71_part_sum {C T : Finset V} {P : Finset (Finset V)}
    (hJG : J ≤ G) (hC : ConnectedOn G C) (hTC : T ⊆ C) (hP : Packing G C P)
    (hFull : unpacked C P = ∅) (hCross : (packingCrossEdges G C P).card + 1 = P.card)
    (hT : T.Nonempty) :
    let Q := P.filter (fun B => (T ∩ B).Nonempty)
    (∑ B ∈ Q, (cutEdges J T (T ∩ B)).card) + 2 ≤ 2 * Q.card := by
  classical
  let Q := P.filter (fun B => (T ∩ B).Nonempty)
  let A := Q.image (fun B => T ∩ B)
  let E := packingCrossEdges G C P ∩ inducedEdges G (covered Q)
  have hc := l71_parts_cover hTC hFull
  obtain ⟨v,hv⟩ := hT
  obtain ⟨B,hB,_⟩ := mem_covered.mp (hc hv)
  have hE := crossEdges_subtree_bound hC hP hFull hCross (filter_subset _ _) (show Q.Nonempty from ⟨B,hB⟩)
  change E.card + 1 ≤ Q.card at hE
  have hi : Set.InjOn (fun B => T ∩ B) Q := by
    intro X hx Y hy he
    by_contra hn
    obtain ⟨v,hv⟩ := (mem_filter.mp hx).2
    change T ∩ X = T ∩ Y at he
    exact disjoint_left.mp (hP.disjoint X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1 hn)
      (mem_inter.mp hv).2 (mem_inter.mp (he ▸ hv)).2
  have hAd : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y := by
    intro X hx Y hy hn
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    exact (hP.disjoint _ (mem_filter.mp hX).1 _ (mem_filter.mp hY).1
      (fun he => hn (congrArg (T ∩ ·) he))).mono inter_subset_right inter_subset_right
  have hCuts : ∀ B ∈ A, cutEdges J T B ⊆ E := by
    intro B hB e he
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hadj,⟨hu,hv⟩,hsep⟩ := mem_cutEdges.mp he
      refine mem_inter.mpr ⟨?_,mem_inducedEdges.mpr ⟨hJG hadj,hc hu,hc hv⟩⟩
      rcases hsep with ⟨huB,hvB⟩ | ⟨hvB,huB⟩
      · exact crossMem hP (mem_filter.mp hX).1 (mem_inter.mp huB).2 (hTC hv)
          (fun h => hvB (mem_inter.mpr ⟨hv,h⟩)) (hJG hadj)
      · rw [Sym2.eq_swap]
        exact crossMem hP (mem_filter.mp hX).1 (mem_inter.mp hvB).2 (hTC hu)
          (fun h => huB (mem_inter.mpr ⟨hu,h⟩)) (hJG hadj.symm)
  change (∑ B ∈ Q, (cutEdges J T (T ∩ B)).card) + 2 ≤ 2 * Q.card
  have hEq := sum_image (f := fun B => (cutEdges J T B).card) hi
  change (∑ B ∈ A, (cutEdges J T B).card) = _ at hEq
  rw [← hEq, sumCutCard hCuts]
  have hSum := sum_le_sum (s := E) (fun e _ => cutCountUpper (J := J) (S := T) hAd e)
  simp only [sum_const_nat (fun _ _ => rfl)] at hSum
  omega

private lemma l71_local_count {S A T : Finset V} {x w : V}
    (hJ : Critical4 J S) (hA : A ⊆ T) (hT : T = (S.erase x).erase w)
    (hq : A.card ≤ 4) :
    A.card * (4 - A.card) ≤ (cutEdges J T A).card +
      (A.filter (fun v => J.Adj v x ∧ J.Adj v w)).card := by
  classical
  rw [contactsCut hA, contacts]
  have hAS : A ⊆ S := hA.trans (hT ▸ (erase_subset _ _).trans (erase_subset _ _))
  have hEach (v : V) (hv : v ∈ A) :
      4 - A.card ≤ (nb J (T \ A) v).card + (if J.Adj v x ∧ J.Adj v w then 1 else 0) := by
    have hAT := nb_split A T hA v (G := J)
    have hTS := nb_split T S (hT ▸ (erase_subset _ _).trans (erase_subset _ _)) v (G := J)
    have hIn : nb J A v ⊆ A.erase v := fun _ h => mem_erase.mpr
      ⟨(mem_nb.mp h).2.ne.symm,(mem_nb.mp h).1⟩
    have hI := card_le_card hIn
    rw [card_erase_of_mem hv] at hI
    have hOut : nb J (S \ T) v ⊆
        ({x,w} : Finset V).filter (J.Adj v) := by
      intro a ha
      obtain ⟨ha,hadj⟩ := mem_nb.mp ha
      refine mem_filter.mpr ⟨?_,hadj⟩
      rw [hT] at ha
      simp only [mem_sdiff,mem_erase] at ha
      simp only [mem_insert,mem_singleton]
      tauto
    have hC := card_le_card hOut
    have h2 : (({x,w} : Finset V).filter (J.Adj v)).card ≤
        1 + (if J.Adj v x ∧ J.Adj v w then 1 else 0) := by
      by_cases hx : J.Adj v x <;> by_cases hw : J.Adj v w
      · have he : ({w} : Finset V).filter (J.Adj v) = {w} := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        rw [filter_insert,if_pos hx,he,if_pos ⟨hx,hw⟩]
        exact (card_insert_le x ({w} : Finset V)).trans (by simp)
      · have he : ({w} : Finset V).filter (J.Adj v) = ∅ := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        simp [filter_insert,hx,hw,he]
      · have he : ({w} : Finset V).filter (J.Adj v) = {w} := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        simp [filter_insert,hx,hw,he]
      · have he : ({w} : Finset V).filter (J.Adj v) = ∅ := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        simp [filter_insert,hx,hw,he]
    have hm := hJ.min_degree (hAS hv)
    have hn := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
    omega
  have hh := sum_le_sum (s := A) hEach
  rw [sum_add_distrib, ← sum_filter] at hh
  simpa only [sum_const_nat (fun _ _ => rfl),Nat.mul_one] using hh

private lemma l71_erase_pair {A : Finset V} {x w v : V}
    (hx : x ∈ A) (hw : w ∈ A) (hNe : x ≠ w) (hSelf : ¬ J.Adj v x) :
    (nb J A v).card = (nb J ((A.erase x).erase w) v).card +
      (if J.Adj v w then 1 else 0) := by
  have h := nb_split (G := J) ((A.erase x).erase w) A
    ((erase_subset _ _).trans (erase_subset _ _)) v
  have hOut : A \ (A.erase x).erase w = {x,w} := by
    ext a
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨hx,by simp⟩
      · exact ⟨hw,by simp⟩
  rw [hOut] at h
  have he : ({w} : Finset V).filter (J.Adj v) = if J.Adj v w then {w} else ∅ := by
    by_cases hvw : J.Adj v w <;> ext a <;> by_cases ha : a = w <;> simp [ha,hvw]
  by_cases hvw : J.Adj v w <;> simpa [nb,filter_insert,hSelf,hvw,he] using h

private lemma l71_neighbor_cut {T B : Finset V} {v : V} (hv : v ∈ T ∩ B) :
    (nb J (T \ (T ∩ B)) v).card ≤ (cutEdges J T (T ∩ B)).card := by
  rw [contactsCut inter_subset_left,contacts]
  exact single_le_sum (f := fun a => (nb J (T \ (T ∩ B)) a).card) (fun _ _ => Nat.zero_le _) hv

private lemma l71_block_ordinary {s : State G} {S C B : Finset V}
    {P : Finset (Finset V)} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hC : C ⊆ s.left) (hP : Packing G C P) (hB : B ∈ P) (hMeet : (S ∩ B).Nonempty) :
    B ⊆ ordinary G s.left := by
  obtain ⟨v,hv⟩ := hMeet
  have hvO := hJ.subset_ordinary hJG hS (mem_inter.mp hv).1
  intro u hu
  refine mem_sdiff.mpr ⟨hC (hP.inside B hB hu),?_⟩
  rintro huCov
  obtain ⟨A,hA,huA⟩ := mem_covered.mp huCov
  have he : B = A := by
    by_contra hn
    exact disjoint_left.mp (red_isolated hA (hP.blocks B hB) ((hP.inside B hB).trans hC) hn) huA hu
  exact (mem_sdiff.mp hvO).2 (mem_covered.mpr ⟨A,hA,he ▸ (mem_inter.mp hv).2⟩)

private lemma l71_common_releasable (hG : Host G) {s : State G} (hs : s.Primary)
    {S C B : Finset V} {P : Finset (Finset V)} {x w v : V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (hw : w ∈ S) (hNe : x ≠ w)
    (hC : C ⊆ (s.left.erase x).erase w) (hP : Packing G C P) (hB : B ∈ P)
    (hvS : v ∈ S) (hvB : v ∈ B) (hxv : G.Adj x v) (hwv : G.Adj w v) :
    s.ReleasableLeft v := by
  have hOrd := hJ.subset_ordinary hJG hS
  have hBO := l71_block_ordinary hJ hJG hS
    (hC.trans ((erase_subset _ _).trans (erase_subset _ _))) hP hB ⟨v,mem_inter.mpr ⟨hvS,hvB⟩⟩
  have hBE := (hP.inside B hB).trans hC
  have hxB : x ∉ B := fun hv => notMem_erase _ _ (mem_of_mem_erase (hBE hv))
  have hwB : w ∉ B := fun hv => notMem_erase _ _ (hBE hv)
  let N := insert x (insert w (B.erase v))
  have hN5 : N.card = 5 := by
    rw [card_insert_of_notMem (by simp [hNe,hxB]),
        card_insert_of_notMem (by simp [hwB]),card_erase_of_mem hvB,(hP.blocks B hB).2]
  have hN : N ⊆ nb G (ordinary G s.left) v := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_nb.mpr ⟨hOrd hx,hxv.symm⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_nb.mpr ⟨hOrd hw,hwv.symm⟩
    · exact mem_nb.mpr ⟨hBO (mem_of_mem_erase ha),
        (hP.blocks B hB).1 v hvB a (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm⟩
  have hl := card_le_card hN
  have hp := s.critical_degrees hG hs hJ hJG hS hvS
  exact hp.2.2.1 (by have := hp.2.1.2; omega)

private lemma l71_part_positive {T C B : Finset V} {P : Finset (Finset V)}
    (hT : ConnectedOn J T) (hTC : T ⊆ C) (hP : Packing G C P) (hFull : unpacked C P = ∅)
    (hM : 2 ≤ (P.filter (fun B => (T ∩ B).Nonempty)).card)
    (hB : B ∈ P.filter (fun B => (T ∩ B).Nonempty)) : 0 < (cutEdges J T (T ∩ B)).card := by
  classical
  have hNe : T ∩ B ≠ T := by
    intro he
    have hSub : T ⊆ B := he ▸ inter_subset_right
    have hQ : (P.filter (fun B => (T ∩ B).Nonempty)) ⊆ {B} := by
      intro A hA
      obtain ⟨v,hv⟩ := (mem_filter.mp hA).2
      apply mem_singleton.mpr
      by_contra hn
      exact disjoint_left.mp (hP.disjoint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hn)
        (mem_inter.mp hv).2 (hSub (mem_inter.mp hv).1)
    have hh := card_le_card hQ
    rw [card_singleton] at hh
    omega
  by_contra hn
  have hz : cutEdges J T (T ∩ B) = ∅ := card_eq_zero.mp (by omega)
  apply hT.2 (T ∩ B) inter_subset_left (mem_filter.mp hB).2 hNe
  intro a ha b hb hab
  exact notMem_empty _ (hz ▸ (mem_cutEdges.mpr
    ⟨hab,⟨(mem_inter.mp ha).1,(mem_sdiff.mp hb).1⟩,Or.inl ⟨ha,(mem_sdiff.mp hb).2⟩⟩ :
      s(a,b) ∈ cutEdges J T (T ∩ B)))

private lemma l71_two_leaves {ι : Type} [DecidableEq ι] (Q : Finset ι) (k : ι → ℕ)
    (hk : ∀ b ∈ Q, 0 < k b) (hSum : (∑ b ∈ Q, k b) + 2 ≤ 2 * Q.card) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ k a = 1 ∧ k b = 1 := by
  let L := Q.filter (fun b => k b = 1)
  have hL : 2 ≤ L.card := by
    have hsum' := sum_le_sum (s := Q) (fun b hb => show
        2 ≤ k b + (if k b = 1 then 1 else 0) from by
          have hh := hk b hb
          split <;> omega)
    rw [sum_add_distrib,← sum_filter] at hsum'
    simp only [sum_const_nat (fun _ _ => rfl),Nat.mul_one] at hsum'
    change Q.card * 2 ≤ (∑ b ∈ Q, k b) + L.card at hsum'
    omega
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1 < L.card by omega)
  exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hn,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩

lemma l71_connected (h1 : DensityH1) (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hShare : s.SharesSupport) {S C : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (hw : w ∈ S) (hNe : x ≠ w)
    (hC : TreeComponent G ((s.left.erase x).erase w) C)
    (hyC : (nb G C y).card ≤ 1) (hMeet : (C ∩ S).Nonempty)
    (hConn : ConnectedOn J ((S.erase x).erase w)) : False := by
  classical
  let T := (S.erase x).erase w
  have hTY : T ⊆ (s.left.erase x).erase w := erase_subset_erase _ (erase_subset_erase _ hS)
  have hTS : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hCS : C ∩ S ⊆ T := by
    intro v hv
    obtain ⟨hvC,hvS⟩ := mem_inter.mp hv
    have he := hC.1 hvC
    exact mem_erase.mpr ⟨(mem_erase.mp he).1,mem_erase.mpr
      ⟨(mem_erase.mp (mem_of_mem_erase he)).1,hvS⟩⟩
  have hTC : T ⊆ C := l71_inside_component hJG hC hConn hTY (by
    obtain ⟨v,hv⟩ := hMeet
    exact ⟨v,mem_inter.mpr ⟨hCS hv,(mem_inter.mp hv).1⟩⟩)
  obtain ⟨hc,P,hP,hFull,hCross⟩ := hC.2.1
  let Q := P.filter (fun B => (T ∩ B).Nonempty)
  let k := fun B => (cutEdges J T (T ∩ B)).card
  let H := S.filter (fun v => (nb J S v).card = 5)
  let HT := T.filter (fun v => (nb J S v).card = 5)
  let e := if J.Adj x w then 1 else 0
  let rx := if (nb J S x).card = 5 then 1 else 0
  let rw' := if (nb J S w).card = 5 then 1 else 0
  have hDeg (v : V) (hv : v ∈ S) : (nb J S v).card ≤ 5 :=
    (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.1
  have hMinx := hJ.min_degree hx
  have hMinw := hJ.min_degree hw
  have hdX : (nb J S x).card = 4 + rx := by
    have hh := hDeg x hx
    unfold rx
    split <;> omega
  have hdW : (nb J S w).card = 4 + rw' := by
    have hh := hDeg w hw
    unfold rw'
    split <;> omega
  have hRel (v : V) (hv : v ∈ S) (h5 : (nb J S v).card = 5) :
      s.ReleasableLeft v ∧ nb J S v = nb G s.left v :=
    (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.2.1 h5
  have hCmn := l71_common_neighbors hG hs hd hyQ
    (mem_erase.mpr ⟨hNe.symm,hS hw⟩) hShare hJ hJG hS hC
  have hCommon : ((C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v)).card ≤ 1 :=
    (card_le_card hCmn).trans hyC
  have hCommonJ {A : Finset V} (hA : A ⊆ T) :
      (A.filter (fun v => J.Adj v x ∧ J.Adj v w)).card ≤ 1 := by
    apply (card_le_card ?_).trans hCommon
    intro v hv
    obtain ⟨hv,hvx,hvw⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hTC (hA hv),hTS (hA hv)⟩,hJG hvx.symm,hJG hvw.symm⟩
  have hxCut := l71_erase_pair (J := J) (v := x) hx hw hNe J.irrefl
  have hwCut := l71_erase_pair (J := J) (v := w) hw hx hNe.symm J.irrefl
  rw [erase_right_comm] at hwCut
  have hSym : J.Adj w x ↔ J.Adj x w := ⟨fun h => h.symm,fun h => h.symm⟩
  simp only [hSym] at hwCut
  change (nb J S x).card = (nb J T x).card + e at hxCut
  change (nb J S w).card = (nb J T w).card + e at hwCut
  have hEle : e ≤ 1 := by unfold e; split <;> omega
  have hRle : rx ≤ 1 ∧ rw' ≤ 1 := by
    constructor
    · unfold rx; split <;> omega
    · unfold rw'; split <;> omega
  have hUnion := card_union_add_card_inter (nb J T x) (nb J T w)
  have hUnionSub := card_le_card
    (union_subset (nb_sub T x) (nb_sub T w) : nb J T x ∪ nb J T w ⊆ T)
  have hInter : (nb J T x ∩ nb J T w).card ≤ 1 := by
    apply (card_le_card ?_).trans (hCommonJ (A := T) Subset.rfl)
    intro v hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨(mem_nb.mp hv).1,(mem_nb.mp hv).2.symm,(mem_nb.mp hw).2.symm⟩
  have hSize := l71_parts_card hTC hP hFull
  change T.card ≤ 4 * Q.card at hSize
  have hM : 2 ≤ Q.card := by omega
  have hCut := l71_cut_pair_le (J := J) (S := S) (T := T) (x := x) (w := w) (by
    intro v hv
    rw [mem_sdiff] at hv
    simp only [T,mem_erase] at hv
    tauto)
  have hB := l71_cut_bound hJ hJG hTS hTC hConn.1 hc hP hFull hCross
  change 2 * Q.card + 2 + HT.card ≤ _ at hB
  have hCount : H.card = HT.card + rx + rw' := by
    have hEq : HT = (H.erase x).erase w := by
      ext v
      simp only [HT,H,T,mem_filter,mem_erase]
      tauto
    have hDel {A : Finset V} {v : V} :
        A.card = (A.erase v).card + (if v ∈ A then 1 else 0) := by
      by_cases hv : v ∈ A
      · simp only [hv,if_pos,card_erase_of_mem]
        have := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
        omega
      · simp [hv,erase_eq_of_notMem]
    have hX := hDel (A := H) (v := x)
    have hW := hDel (A := H.erase x) (v := w)
    simp only [H,mem_filter,hx,true_and] at hX
    have hWmem : w ∈ H.erase x ↔ (nb J S w).card = 5 := by
      simp [H,hw,show w ≠ x from hNe.symm]
    rw [if_congr hWmem rfl rfl] at hW
    change H.card = (H.erase x).card + rx at hX
    change (H.erase x).card = ((H.erase x).erase w).card + rw' at hW
    rw [hEq]
    omega
  have h13 : 2 * Q.card + H.card + 2 * e ≤ 6 + 2 * rx + 2 * rw' := by omega
  obtain ⟨hOrder,hEven⟩ := l71_order_bound h1 hJ hDeg
  change S.card ≤ 2 * H.card + 5 at hOrder
  have hEven : Even H.card := hEven
  have hTotal : S.card = T.card + 2 := by
    have hw' := mem_erase.mpr ⟨hNe.symm,hw⟩
    have hPos := card_pos.mpr (show (S.erase x).Nonempty from ⟨w,hw'⟩)
    change S.card = ((S.erase x).erase w).card + 2
    rw [card_erase_of_mem hw',card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at hPos
    omega
  have hSum := l71_part_sum hJG hc hTC hP hFull hCross hConn.1
  change (∑ B ∈ Q, k B) + 2 ≤ 2 * Q.card at hSum
  have hPos (B : Finset V) (hB : B ∈ Q) : 0 < k B :=
    l71_part_positive hConn hTC hP hFull hM hB
  have hFour (B : Finset V) (hB : B ∈ Q) (hk : k B = 1) : (T ∩ B).card = 4 := by
    have hUp := (card_le_card (inter_subset_right : T ∩ B ⊆ B)).trans
      (hP.blocks B (mem_filter.mp hB).1).2.le
    have hLo := card_pos.mpr (mem_filter.mp hB).2
    have hL := l71_local_count hJ inter_subset_left rfl hUp
    change (T ∩ B).card * (4 - (T ∩ B).card) ≤
      k B + ((T ∩ B).filter (fun v => J.Adj v x ∧ J.Adj v w)).card at hL
    have hcm := hCommonJ (A := T ∩ B) inter_subset_left
    by_contra hn
    have hCases : (T ∩ B).card = 1 ∨ (T ∩ B).card = 2 ∨ (T ∩ B).card = 3 := by omega
    rcases hCases with he | he | he <;> rw [he,hk] at hL <;> norm_num at hL <;> omega
  obtain ⟨A,hA,B,hB,hAB,hka,hkb⟩ := l71_two_leaves Q k hPos hSum
  have hAB8 : 8 ≤ T.card := by
    have hDis := (hP.disjoint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB).mono
      (inter_subset_right : T ∩ A ⊆ A) (inter_subset_right : T ∩ B ⊆ B)
    have hCard := card_le_card (union_subset inter_subset_left inter_subset_left :
      (T ∩ A) ∪ (T ∩ B) ⊆ T)
    rw [card_union_of_disjoint hDis,hFour A hA hka,hFour B hB hkb] at hCard
    exact hCard
  have hH4 : 4 ≤ H.card := by obtain ⟨n,hn⟩ := hEven; omega
  have hSmall (m : ℕ) (hm : Q.card = m) (D : Finset V) (hD : D ∈ Q) :
      k D ≤ m - 1 := by
    have hRest := sum_le_sum (s := Q.erase D) (fun B hb => show 1 ≤ k B from
      hPos B (mem_of_mem_erase hb))
    have hEq := sum_erase_add Q k hD
    rw [sum_const_nat (fun _ _ => rfl),Nat.mul_one,card_erase_of_mem hD] at hRest
    omega
  by_cases hBoth : rx = 1 ∧ rw' = 1 ∧ e = 0
  · have hx5 : (nb J S x).card = 5 := by omega
    have hw5 : (nb J S w).card = 5 := by omega
    have hJxw : ¬ J.Adj x w := by
      intro hh
      have he : e = 1 := if_pos hh
      omega
    have hGxw : ¬ G.Adj x w := fun hh =>
      hJxw (mem_nb.mp ((hRel x hx hx5).2.symm ▸ mem_nb.mpr ⟨hS hw,hh⟩)).2
    have hSupp : nb G s.right x ≠ nb G s.right w := fun he => hGxw
      (l311_adj_of_shared hG hs hJ hJG hS hx (hS hw) hNe (hRel x hx hx5).1 (hRel w hw hw5).1 he)
    have hNo {v : V} (hv : v ∈ T) (hxv : G.Adj x v) (hwv : G.Adj w v) : False := by
      obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull hv)
      have hVR := l71_common_releasable hG hs hJ hJG hS hx hw hNe hC.1 hP
        (mem_filter.mp hD).1 (hTS hv) hvD hxv hwv
      exact hSupp ((hShare x v (hS hx) (hS (hTS hv)) (hRel x hx hx5).1 hVR hxv).trans
        (hShare w v (hS hw) (hS (hTS hv)) (hRel w hw hw5).1 hVR hwv).symm)
    have hTwo : Disjoint (nb J T x) (nb J T w) := disjoint_left.mpr fun v hv hw =>
      hNo (mem_nb.mp hv).1 (hJG (mem_nb.mp hv).2) (hJG (mem_nb.mp hw).2)
    rw [card_union_of_disjoint hTwo] at hUnionSub
    have hm : Q.card = 3 := by omega
    have hh : H.card = 4 := by omega
    have hFullPart (D : Finset V) (hD : D ∈ Q) : (T ∩ D).card = 4 := by
      have hUp := (card_le_card (inter_subset_right : T ∩ D ⊆ D)).trans
        (hP.blocks D (mem_filter.mp hD).1).2.le
      have hLo := card_pos.mpr (mem_filter.mp hD).2
      have hL := l71_local_count hJ inter_subset_left rfl hUp
      change (T ∩ D).card * (4 - (T ∩ D).card) ≤
        k D + ((T ∩ D).filter (fun v => J.Adj v x ∧ J.Adj v w)).card at hL
      have hZero : (T ∩ D).filter (fun v => J.Adj v x ∧ J.Adj v w) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv,hvx,hvw⟩ := mem_filter.mp hv
        exact hNo (mem_inter.mp hv).1 (hJG hvx.symm) (hJG hvw.symm)
      rw [hZero,card_empty,add_zero] at hL
      have hK := hSmall 3 hm D hD
      by_contra hn
      have hCases : (T ∩ D).card = 1 ∨ (T ∩ D).card = 2 ∨ (T ∩ D).card = 3 := by omega
      rcases hCases with he | he | he <;> rw [he] at hL <;> norm_num at hL <;> omega
    have hEq : Q.biUnion (fun D => T ∩ D) = T := by
      ext v
      constructor
      · intro hv
        obtain ⟨D,_,hvD⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp hvD).1
      · intro hv
        obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull hv)
        exact mem_biUnion.mpr ⟨D,hD,mem_inter.mpr ⟨hv,hvD⟩⟩
    have hCard : (Q.biUnion (fun D => T ∩ D)).card = 4 * Q.card := by
      rw [card_biUnion, sum_congr rfl hFullPart]
      · simp [Nat.mul_comm]
      · intro D hD E hE hn
        exact (hP.disjoint D (mem_filter.mp hD).1 E (mem_filter.mp hE).1 hn).mono
          inter_subset_right inter_subset_right
    rw [hEq] at hCard
    omega
  · have hm : Q.card = 2 := by omega
    have hh : H.card = 4 := by omega
    have hAtMost (D : Finset V) (hD : D ∈ Q) : k D ≤ 1 := hSmall 2 hm D hD
    have hY (v : V) (hv : v ∈ HT) (hSup : nb G s.right v = nb G s.right x) :
        v ∈ nb G C y := by
      exact mem_nb.mpr ⟨hTC (mem_filter.mp hv).1,(mem_nb.mp (hSup.symm ▸ hyQ)).2.symm⟩
    have hEndpoint (v : V) (hv : v ∈ HT) (h4 : (nb J T v).card ≤ 4) :
        J.Adj v x ∨ J.Adj v w := by
      by_contra hn
      push Not at hn
      have heq := l71_erase_pair (J := J) hx hw hNe hn.1
      simp only [hn.2,if_false,add_zero] at heq
      have h5 := (mem_filter.mp hv).2
      change (nb J S v).card = (nb J T v).card at heq
      omega
    by_cases hr : rx = 1 ∧ rw' = 1
    · have he : e = 1 := by omega
      have hx5 : (nb J S x).card = 5 := by omega
      have hw5 : (nb J S w).card = 5 := by omega
      have hxw : J.Adj x w := by
        by_contra hn
        have : e = 0 := if_neg hn
        omega
      have hEq := hShare w x (hS hw) (hS hx) (hRel w hw hw5).1 (hRel x hx hx5).1 (hJG hxw.symm)
      have hCard : 2 ≤ HT.card := by omega
      have hSub : HT ⊆ nb G C y := by
        intro v hv
        obtain ⟨hvT,hv5⟩ := mem_filter.mp hv
        obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull hvT)
        have hIn : v ∈ T ∩ D := mem_inter.mpr ⟨hvT,hvD⟩
        have hI := nb_split (G := J) (T ∩ D) T inter_subset_left v
        have hLocal := l71_neighbor_cut (J := J) hIn
        change _ ≤ k D at hLocal
        have hNb : nb J (T ∩ D) v ⊆ (T ∩ D).erase v := fun _ h =>
          mem_erase.mpr ⟨(mem_nb.mp h).2.ne.symm,(mem_nb.mp h).1⟩
        have hCard := card_le_card hNb
        rw [card_erase_of_mem hIn] at hCard
        have hD4 := (card_le_card (inter_subset_right : T ∩ D ⊆ D)).trans
          (hP.blocks D (mem_filter.mp hD).1).2.le
        have hkD := hAtMost D hD
        have hR := (hRel v (hTS hvT) hv5).1
        apply hY v hv
        rcases hEndpoint v hv (by omega) with hadj | hadj
        · exact hShare v x (hS (hTS hvT)) (hS hx) hR (hRel x hx hx5).1 (hJG hadj)
        · exact (hShare v w (hS (hTS hvT)) (hS hw) hR (hRel w hw hw5).1 (hJG hadj)).trans hEq
      have := card_le_card hSub
      omega
    · have hr1 : rx + rw' = 1 := by omega
      have hHT : HT.card = 3 := by omega
      have hUnion : HT ⊆ (HT ∩ A) ∪ (HT ∩ B) := by
        intro v hv
        obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull (mem_filter.mp hv).1)
        have hQ : Q = {A,B} := by
          apply (eq_of_subset_of_card_le ?_ (by simp [hm,hAB])).symm
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hA
          · exact (mem_singleton.mp hz).symm ▸ hB
        change D ∈ Q at hD
        rw [hQ] at hD
        rcases mem_insert.mp hD with rfl | hD
        · exact mem_union_left _ (mem_inter.mpr ⟨hv,hvD⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hv,(mem_singleton.mp hD) ▸ hvD⟩)
      have hPair : ∃ D ∈ Q, 2 ≤ (HT ∩ D).card := by
        by_contra hn
        push Not at hn
        have hg := (card_le_card hUnion).trans (card_union_le _ _)
        have ha := hn A hA
        have hb := hn B hB
        omega
      obtain ⟨D,hD,hTwo⟩ := hPair
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (HT ∩ D).card by omega)
      have haT := (mem_filter.mp (mem_inter.mp ha).1).1
      have hbT := (mem_filter.mp (mem_inter.mp hb).1).1
      have ha5 := (mem_filter.mp (mem_inter.mp ha).1).2
      have hb5 := (mem_filter.mp (mem_inter.mp hb).1).2
      have haR := (hRel a (hTS haT) ha5).1
      have hbR := (hRel b (hTS hbT) hb5).1
      have hABsup := hShare a b (hS (hTS haT)) (hS (hTS hbT)) haR hbR
        ((hP.blocks D (mem_filter.mp hD).1).1 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 hab)
      have hHit (v : V) (hv : v ∈ HT ∩ D) (hMiss : ¬ (J.Adj v x ∧ J.Adj v w)) :
          ∃ u ∈ T \ (T ∩ D), J.Adj v u := by
        by_contra hn
        push Not at hn
        have hN : nb J T v ⊆ (T ∩ D).erase v := by
          intro u hu
          obtain ⟨hu,hadj⟩ := mem_nb.mp hu
          refine mem_erase.mpr ⟨hadj.ne.symm,?_⟩
          by_contra h
          exact hn u (mem_sdiff.mpr ⟨hu,h⟩) hadj
        have hIn : v ∈ T ∩ D := mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hv).1).1,(mem_inter.mp hv).2⟩
        have hCard := card_le_card hN
        rw [card_erase_of_mem hIn] at hCard
        have hD4 := (card_le_card (inter_subset_right : T ∩ D ⊆ D)).trans
          (hP.blocks D (mem_filter.mp hD).1).2.le
        have h5 := (mem_filter.mp (mem_inter.mp hv).1).2
        by_cases hxv : J.Adj v x
        · have hnv : ¬ J.Adj v w := fun hh => hMiss ⟨hxv,hh⟩
          have hNb := l71_erase_pair (J := J) hw hx hNe.symm hnv
          rw [erase_right_comm] at hNb
          change (nb J S v).card = (nb J T v).card + (if J.Adj v x then 1 else 0) at hNb
          simp only [hxv,if_true] at hNb
          omega
        · have hNb := l71_erase_pair (J := J) hx hw hNe hxv
          change (nb J S v).card = (nb J T v).card + (if J.Adj v w then 1 else 0) at hNb
          split at hNb <;> omega
      have hBothAdj (v : V) (hv : v ∈ HT ∩ D) (hAdj : J.Adj v x ∧ J.Adj v w) :
          nb G s.right v = nb G s.right x :=
        hShare v x (hS (hTS (mem_filter.mp (mem_inter.mp hv).1).1)) (hS hx)
          (hRel v (hTS (mem_filter.mp (mem_inter.mp hv).1).1) (mem_filter.mp (mem_inter.mp hv).1).2).1
          hd.releasable (hJG hAdj.1)
      have hOne : (J.Adj a x ∧ J.Adj a w) ∨ (J.Adj b x ∧ J.Adj b w) := by
        by_contra hn
        push Not at hn
        obtain ⟨u,hu,hau⟩ := hHit a ha (fun h => hn.1 h.1 h.2)
        obtain ⟨v,hv,hbv⟩ := hHit b hb (fun h => hn.2 h.1 h.2)
        have hAu : s(a,u) ∈ cutEdges J T (T ∩ D) := mem_cutEdges.mpr
          ⟨hau,⟨haT,(mem_sdiff.mp hu).1⟩,Or.inl ⟨mem_inter.mpr ⟨haT,(mem_inter.mp ha).2⟩,(mem_sdiff.mp hu).2⟩⟩
        have hBv : s(b,v) ∈ cutEdges J T (T ∩ D) := mem_cutEdges.mpr
          ⟨hbv,⟨hbT,(mem_sdiff.mp hv).1⟩,Or.inl ⟨mem_inter.mpr ⟨hbT,(mem_inter.mp hb).2⟩,(mem_sdiff.mp hv).2⟩⟩
        have hEq := card_le_one.mp (hAtMost D hD) _ hAu _ hBv
        rcases Sym2.eq_iff.mp hEq with h | h
        · exact hab h.1
        · exact (mem_sdiff.mp hv).2 (h.1 ▸ mem_inter.mpr ⟨haT,(mem_inter.mp ha).2⟩)
      have hAsup : nb G s.right a = nb G s.right x := hOne.elim (hBothAdj a ha)
        (fun h => hABsup.trans (hBothAdj b hb h))
      exact hab (card_le_one.mp hyC _ (hY a (mem_inter.mp ha).1 hAsup) _
        (hY b (mem_inter.mp hb).1 (hABsup.symm.trans hAsup)))

theorem l71 (h1 : DensityH1) (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hw : w ∈ s.left.erase x) (hShare : s.SharesSupport)
    {S C : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hC : TreeComponent G ((s.left.erase x).erase w) C)
    (hyC : (nb G C y).card ≤ 1) (hMeet : (C ∩ S).Nonempty) :
    ∃ E D, Detachable J S x w E D ∧ C ∩ S = D := by
  classical
  let T := (S.erase x).erase w
  have hMeet' : (S ∩ C).Nonempty := by rwa [inter_comm]
  obtain ⟨hx,hwS⟩ := l71_endpoints_mem hG hs hJ hJG hS hC hMeet'
  have hne := (mem_erase.mp hw).1.symm
  have hT : T.Nonempty := by
    obtain ⟨v,hv⟩ := hMeet
    have hV := hC.1 (mem_inter.mp hv).1
    exact ⟨v,mem_erase.mpr ⟨(mem_erase.mp hV).1,
      mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hV)).1,(mem_inter.mp hv).2⟩⟩⟩
  by_cases hConn : ConnectedOn J T
  · exact (l71_connected h1 hG hs hd hyQ hShare hJ hJG hS hx hwS hne hC hyC hMeet hConn).elim
  · have hspl : ∃ E ⊆ T, E.Nonempty ∧ E ≠ T ∧ Anticomplete J E (T \ E) := by
      by_contra hn
      push Not at hn
      exact hConn ⟨hT,hn⟩
    obtain ⟨E,hET,hE,hEn,hAnti⟩ := hspl
    let D := T \ E
    have hD : D.Nonempty := by
      obtain ⟨a,ha,hn⟩ := not_subset.mp (fun h => hEn (hET.antisymm h))
      exact ⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩
    have hSep : PairSeparation J S x w E D :=
      (BK.PairSeparation.mk (hne) (hx) (hwS) (hE) (hD) (union_sdiff_of_subset hET) (disjoint_sdiff) (hAnti))
    have hDeg : ∀ v ∈ S, (nb J S v).card ≤ 5 := fun v hv =>
      (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.1
    have hY : T ⊆ (s.left.erase x).erase w := erase_subset_erase _ (erase_subset_erase _ hS)
    have hCS : C ∩ S ⊆ T := by
      intro v hv
      have hV := hC.1 (mem_inter.mp hv).1
      exact mem_erase.mpr ⟨(mem_erase.mp hV).1,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hV)).1,(mem_inter.mp hv).2⟩⟩
    have hCommon := (card_le_card (l71_common_neighbors hG hs hd hyQ hw hShare hJ hJG hS hC)).trans hyC
    rcases (hSep.l310_relations hJ).2 with ⟨heq,hneq⟩ | ⟨heq,hneq⟩
    · exact ⟨E,D,l71_separated h1 hJ hJG hDeg hSep heq hneq hY hCS hC hMeet hCommon⟩
    · exact ⟨D,E,l71_separated h1 hJ hJG hDeg (l71_flip_shores hSep) heq hneq hY hCS hC hMeet hCommon⟩

theorem l73 (h1 : DensityH1) (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (h5 : (nb J S x).card = 5) (hShare : s.SharesSupport)
    (hw : w ∈ s.left.erase x) (hwR : s.ReleasableLeft w) :
    (t.ReleasableLeft w ∧ nb G t.right w =
      if nb G s.right w = nb G s.right x then insert x ((nb G s.right w).erase y)
      else nb G s.right w) ∨ ∃ E D, Detachable J S x w E D ∧ nb G D y = ∅ := by
  rcases l73_of_tree_intersection hG hs hd hyQ hJ hJG hS hx h5 hShare hw hwR
    (fun _ hC hy hM => l71 h1 hG hs hd hyQ hw hShare hJ hJG hS hC hy hM) with hp | hD
  · exact Or.inl ⟨hp,(l73_trial_contacts hG hs hd hyQ hJ hJG hS hx hShare hw hwR).2.2.2⟩
  · exact Or.inr hD

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

@[simp] lemma mem_releasables_bk {s : State G} {v : V} :
    v ∈ s.releasables ↔ v ∈ s.left ∧ s.ReleasableLeft v := by
  classical
  exact mem_filter

lemma replacement_opposite_releasables (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x) :
    t.swap.releasables = s.swap.releasables := by
  have ht := (replacementInfo hG hs hd).2.2.2.1
  have hOrd := (replacement_opposite hG hs hd hyQ).1
  ext v
  simp only [mem_releasables_bk]
  constructor
  · rintro ⟨hv,hr⟩
    have hvO : v ∈ ordinary G t.right := (releasable_support hG (primary_swap ht) hv hr).1
    have hvO' := hOrd ▸ hvO
    have he : marginal G t.right v = marginal G s.right v := by
      rw [marginal_ordinary hvO,marginal_ordinary hvO',hOrd]
    refine ⟨(mem_sdiff.mp hvO').1,?_⟩
    change marginal G s.right v = 5
    exact he.symm ▸ (show marginal G t.right v = 5 from hr)
  · rintro ⟨hv,hr⟩
    have hvO : v ∈ ordinary G s.right := (releasable_support hG (primary_swap hs) hv hr).1
    have hvO' := hOrd.symm ▸ hvO
    have he : marginal G s.right v = marginal G t.right v := by
      rw [marginal_ordinary hvO,marginal_ordinary hvO',hOrd]
    refine ⟨(mem_sdiff.mp hvO').1,?_⟩
    change marginal G t.right v = 5
    exact he.symm ▸ (show marginal G s.right v = 5 from hr)

private lemma l74_o5_contact (hG : Host G) {s : State G} (hs : s.Primary)
    (hShare : s.SharesSupport) {S E D : Finset V} (hJG : J ≤ G) (hS : S ⊆ s.left)
    (c : O5Copy J S) {x w b : V} (hD : Detachable J S x w E D)
    (hb : b ∈ s.releasables.erase x) (hSup : nb G s.right b = nb G s.right x) :
    b ∈ D := by
  classical
  have hJ := c.critical
  have hsD := (BK.Detachable.sep hD)
  have hDeg (v : V) (hv : v ∈ S) : (nb J S v).card ≤ 5 :=
    (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.1
  obtain ⟨hc1,hc2⟩ := hD.color_relations hJ
  obtain ⟨_,_,_,_,hx5,hw5⟩ := hsD.l310_degrees hJ hDeg hc1 hc2
  obtain ⟨hbNe,hbR⟩ := mem_erase.mp hb
  obtain ⟨hbL,hbR⟩ := mem_releasables_bk.mp hbR
  have hxR := (s.critical_degrees hG hs hJ hJG hS (BK.PairSeparation.hu hsD)).2.2.2.2.1 hx5
  have hwR := (s.critical_degrees hG hs hJ hJG hS (BK.PairSeparation.hv hsD)).2.2.2.2.1 hw5
  have hxw := (hsD.l310_relations hJ).1
  have hxwG : ¬ G.Adj x w := fun h =>
    hxw (mem_nb.mp (hxR.2.symm ▸ mem_nb.mpr ⟨hS (BK.PairSeparation.hv hsD),h⟩)).2
  have hxb := l311_adj_of_shared hG hs hJ hJG hS (BK.PairSeparation.hu hsD) hbL hbNe.symm hxR.1 hbR hSup.symm
  have hxbJ := (mem_nb.mp (hxR.2.symm ▸ mem_nb.mpr ⟨hbL,hxb⟩ : b ∈ nb J S x))
  have hbw : ¬ J.Adj b w := fun h =>
    hxwG (l311_adj_of_shared hG hs hJ hJG hS (BK.PairSeparation.hu hsD) (hS (BK.PairSeparation.hv hsD)) (BK.PairSeparation.ne hsD) hxR.1 hwR.1
      (hSup.symm.trans (hShare b w hbL (hS (BK.PairSeparation.hv hsD)) hbR hwR.1 (hJG h))))
  obtain ⟨i,hi⟩ := c.exists_vertex (BK.PairSeparation.hu hsD)
  obtain ⟨j,hj⟩ := c.exists_vertex (BK.PairSeparation.hv hsD)
  obtain ⟨k,hk⟩ := c.exists_vertex hxbJ.1
  have hiH : i.val < 2 := by
    have h := c.degree i
    rw [hi,hx5] at h
    split at h <;> omega
  have hjH : j.val < 2 := by
    have h := c.degree j
    rw [hj,hw5] at h
    split at h <;> omega
  have hij : i ≠ j := fun e => (BK.PairSeparation.ne hsD) (hi.symm.trans (e ▸ hj))
  have hkHigh : 5 ≤ k.val := by
    have hxk : o5Graph.Adj i k := ((BK.O5Copy.adj c) i k).mp (hi.symm ▸ hk.symm ▸ hxbJ.2)
    have hwk : ¬ o5Graph.Adj j k := fun hh => hbw (hj ▸ hk ▸ (((BK.O5Copy.adj c) j k).mpr hh).symm)
    exact (show ∀ i j k : Fin 9, i.val < 2 → j.val < 2 → i ≠ j →
      o5Graph.Adj i k → ¬ o5Graph.Adj j k → 5 ≤ k.val by decide) i j k hiH hjH hij hxk hwk
  let R := ((univ : Finset (Fin 9)).filter (fun i => 5 ≤ i.val)).map (BK.O5Copy.vertices c)
  have hDR : D ⊆ R := by
    intro v hv
    have hvS := mem_of_mem_erase (mem_of_mem_erase
      ((BK.PairSeparation.split hsD) ▸ mem_union_right E hv : v ∈ (S.erase x).erase w))
    obtain ⟨l,hl⟩ := c.exists_vertex hvS
    apply mem_map.mpr
    refine ⟨l,mem_filter.mpr ⟨mem_univ _,?_⟩,hl⟩
    have hlo := hD.low hJ hv
    rw [← hl,c.degree] at hlo
    have hlLo : ¬ l.val < 2 := by split at hlo <;> omega
    have hlNo : ¬ (o5Graph.Adj i l ∧ o5Graph.Adj j l) := fun h =>
      hsD.l310_no_common hJ hc1 hv (hi ▸ hl ▸ ((BK.O5Copy.adj c) i l).mpr h.1)
        (hj ▸ hl ▸ ((BK.O5Copy.adj c) j l).mpr h.2)
    exact (show ∀ i j l : Fin 9, i.val < 2 → j.val < 2 → i ≠ j → ¬ l.val < 2 →
      ¬ (o5Graph.Adj i l ∧ o5Graph.Adj j l) → 5 ≤ l.val by decide) i j l hiH hjH hij hlLo hlNo
  have hR : R.card = 4 := by rw [card_map]; decide
  have hEq := eq_of_subset_of_card_le hDR (by rw [hR,(BK.Detachable.four hD)])
  exact hEq.symm ▸ mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hkHigh⟩,hk⟩

private lemma l74_survives (h1 : DensityH1) (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y b : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hShare : s.SharesSupport) {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G)
    (hS : S ⊆ s.left) (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hType : ¬ DetachableEndpoint J S x ∨ Nonempty (O5Copy J S))
    (hb : b ∈ s.releasables.erase x) (hbQ : nb G s.right b = nb G s.right x) :
    insert y (s.releasables.erase x) ⊆ t.releasables := by
  obtain ⟨hl,_,_,_,hyRel,hyL⟩ := replacementInfo hG hs hd
  have hby : G.Adj y b := (mem_nb.mp (hbQ.symm ▸ hyQ)).2.symm
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · exact mem_releasables_bk.mpr ⟨hyL,hyRel⟩
  · obtain ⟨hwNe,hwR⟩ := mem_erase.mp hw
    obtain ⟨hwL,hwR⟩ := mem_releasables_bk.mp hwR
    have hwE := mem_erase.mpr ⟨hwNe,hwL⟩
    rcases l73 h1 hG hs hd hyQ hJ hJG hS hx hx5 hShare hwE hwR with hw' | ⟨E,D,hD,hyD⟩
    · exact mem_releasables_bk.mpr ⟨hl.symm ▸ mem_insert_of_mem hwE,hw'.1⟩
    · rcases hType with hn | ho
      · exact (hn ⟨w,E,D,hD⟩).elim
      · obtain ⟨c⟩ := ho
        exact (notMem_empty _ (hyD ▸ mem_nb.mpr
          ⟨l74_o5_contact hG hs hShare hJG hS c hD hb hbQ,hby⟩)).elim

private lemma exchange_ordinary_sets {A C : Finset V} {x y : V} (hy : y ∉ C) :
    insert y (A.erase x) \ C = insert y ((A \ C).erase x) := by
  ext v
  simp only [mem_sdiff,mem_insert,mem_erase]
  constructor
  · rintro ⟨rfl | ⟨hne,hv⟩,hn⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hne,hv,hn⟩
  · rintro (rfl | ⟨hne,hv,hn⟩)
    · exact ⟨Or.inl rfl,hy⟩
    · exact ⟨Or.inr ⟨hne,hv⟩,hn⟩

private theorem l74_with_preservation (preserve : BKMovePremises.Preservation G) (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s t : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) {x y : V}
    (hm : I.DirectedMove H root base s t x y) :
    I.OptimalState H root base t ∧
      ordinary G t.left = insert y ((ordinary G s.left).erase x) ∧
      t.releasables = insert y (s.releasables.erase x) ∧
      t.swap.releasables = s.swap.releasables := by
  classical
  obtain ⟨hs,ht,hd,hyQ,⟨J,d,S,hJ,hJG,hS,hx,hx5,hType⟩,b,hb,hbQ⟩ := hm
  let _ : DecidableRel J.Adj := d
  have hP : s.Primary := F.primary s hs.1.1.1.1
  have hShare := hGeom.1 s hs.1.1.1 false
  change s.SharesSupport at hShare
  have hbL := mem_releasables_bk.mp (mem_of_mem_erase hb)
  have hby : G.Adj y b := (mem_nb.mp (hbQ.symm ▸ hyQ)).2.symm
  have hbO := (releasable_support hG hP hbL.1 hbL.2).1
  obtain ⟨htR,hRed⟩ := preserve h1 hG I ha hTips hAd hGeom hs.1 ht
    hJ hJG hS hx hx5 hd hyQ ⟨b,mem_erase.mpr ⟨(mem_erase.mp hb).1,hbO⟩,hby⟩
  obtain ⟨hl,_,hyR,htP,hyRel,hyL⟩ := replacementInfo hG hP hd
  have hOR := (replacement_opposite_releasables hG hP hd hyQ)
  have hOld := l74_survives h1 hG hP hd hyQ hShare hJ hJG hS hx hx5 hType hb hbQ
  have hSize : (insert y (s.releasables.erase x)).card = s.releasables.card := by
    have hxR : x ∈ s.releasables := mem_releasables_bk.mpr ⟨hd.occupied,hd.releasable⟩
    have hyN : y ∉ s.releasables.erase x := fun h =>
      disjoint_left.mp s.sepSides (mem_releasables_bk.mp (mem_of_mem_erase h)).1 hyR
    rw [card_insert_of_notMem hyN,card_erase_of_mem hxR]
    have := card_pos.mpr (show s.releasables.Nonempty from ⟨x,hxR⟩)
    omega
  have hLE := card_le_card hOld
  rw [hSize] at hLE
  have hGE := hs.2 t htR
  change t.releasables.card + t.swap.releasables.card ≤
    s.releasables.card + s.swap.releasables.card at hGE
  rw [hOR] at hGE
  have hOpt : I.OptimalState H root base t := by
    refine ⟨htR,fun u hu => (hs.2 u hu).trans ?_⟩
    change s.releasables.card + s.swap.releasables.card ≤
      t.releasables.card + t.swap.releasables.card
    rw [hOR]
    omega
  have hyOrd := (releasable_support hG htP hyL hyRel).1
  refine ⟨hOpt,?_,(eq_of_subset_of_card_le hOld (by omega)).symm,hOR⟩
  have hyMiss : y ∉ covered (red G s.left) := hRed ▸ (mem_sdiff.mp hyOrd).2
  change t.left \ covered (red G t.left) = insert y ((s.left \ covered (red G s.left)).erase x)
  rw [hRed,hl]
  exact exchange_ordinary_sets hyMiss

section MoveReach

variable {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root base : State G)

end MoveReach

end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro V _ _ G _ preserve
  exact BK.l74_with_preservation preserve
