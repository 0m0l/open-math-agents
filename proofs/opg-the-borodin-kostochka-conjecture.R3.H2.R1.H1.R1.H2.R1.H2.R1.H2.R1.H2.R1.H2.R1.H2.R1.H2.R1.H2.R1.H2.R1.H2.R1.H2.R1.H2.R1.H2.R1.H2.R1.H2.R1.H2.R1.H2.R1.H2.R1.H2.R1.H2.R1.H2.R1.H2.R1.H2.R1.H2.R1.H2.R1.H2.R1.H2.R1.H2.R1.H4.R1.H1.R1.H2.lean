import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

namespace BK
instance (s : OreForm) : DecidableRel s.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (s.adjacent a b = true))
instance : DecidableRel o5Graph.Adj :=
  fun a b => inferInstanceAs (Decidable (OreForm.o5.adjacent a b = true))
end BK

namespace BK

open Finset

section defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The colours that do not occur on the neighbours of `i` in `R`. -/
def lst (R : Finset V) (c : V → Fin 8) (i : V) : Finset (Fin 8) := univ \ (nb G R i).image c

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

lemma Clq.union {S T : Finset V} (hS : Clq G S) (hT : Clq G T)
    (h : ∀ a ∈ S, ∀ b ∈ T, a ≠ b → G.Adj a b) : Clq G (S ∪ T) := by
  intro a ha b hb hab
  rcases mem_union.mp ha with h1 | h1
  · rcases mem_union.mp hb with h2 | h2
    · exact hS a h1 b h2 hab
    · exact h a h1 b h2 hab
  · rcases mem_union.mp hb with h2 | h2
    · exact (h b h2 a h1 hab.symm).symm
    · exact hT a h1 b h2 hab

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

lemma nb_univ_split (S : Finset V) (v : V) :
    (nb G univ v).card = (nb G S v).card + (nb G (univ \ S) v).card :=
  nb_split S univ (subset_univ _) v

lemma nb_clq {S : Finset V} (h : Clq G S) {v : V} (hv : v ∈ S) : nb G S v = S.erase v := by
  ext x
  rw [mem_nb, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2.ne', h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h v hv x h2 (Ne.symm h1)⟩

lemma nb_clq_card {S : Finset V} (h : Clq G S) {v : V} (hv : v ∈ S) :
    (nb G S v).card = S.card - 1 := by rw [nb_clq h hv, card_erase_of_mem hv]

lemma mem_lst {R : Finset V} {c : V → Fin 8} {i : V} {a : Fin 8} :
    a ∈ lst G R c i ↔ ∀ u ∈ R, G.Adj i u → c u ≠ a := by
  simp only [lst, mem_sdiff, mem_univ, true_and, mem_image, mem_nb, not_exists, not_and, and_imp]

lemma lst_card (R : Finset V) (c : V → Fin 8) (i : V) :
    (lst G R c i).card = 8 - ((nb G R i).image c).card := by
  rw [lst, card_univ_diff, Fintype.card_fin]

/-- The list of `i ∈ W` against a coloured exterior has size at least `d_W(i) - 1`. -/
lemma Host.lst_ge (hG : Host G) (W : Finset V) (c : V → Fin 8) (i : V) :
    (nb G W i).card ≤ (lst G (univ \ W) c i).card + 1 := by
  have h1 := hG.deg i
  rw [nb_univ_split W i] at h1
  have h2 : ((nb G (univ \ W) i).image c).card ≤ (nb G (univ \ W) i).card := card_image_le
  rw [lst_card]
  omega

/-- A list colouring of `W` against a coloured exterior is impossible. -/
lemma Host.no_ext (hG : Host G) {W : Finset V} {c : V → Fin 8} (hc : PC G (univ \ W) c)
    {d : V → Fin 8} (hd : PC G W d) (hl : ∀ i ∈ W, d i ∈ lst G (univ \ W) c i) : False := by
  refine hG.nc (fun v => if v ∈ W then d v else c v) ?_
  intro a _ b _ hab
  by_cases ha : a ∈ W
  · by_cases hb : b ∈ W
    · simp only [ha, hb, if_true]; exact hd a ha b hb hab
    · simp only [ha, hb, if_true, if_false]
      exact ((mem_lst.mp (hl a ha)) b (mem_sdiff.mpr ⟨mem_univ _, hb⟩) hab).symm
  · by_cases hb : b ∈ W
    · simp only [ha, hb, if_true, if_false]
      exact (mem_lst.mp (hl b hb)) a (mem_sdiff.mpr ⟨mem_univ _, ha⟩) hab.symm
    · simp only [ha, hb, if_false]
      exact hc a (mem_sdiff.mpr ⟨mem_univ _, ha⟩) b (mem_sdiff.mpr ⟨mem_univ _, hb⟩) hab

/-- Hall's theorem for lists on a set. -/
lemma hall {α : Type} [DecidableEq α] (S : Finset V) (L : V → Finset α) (a0 : α)
    (h : ∀ X ⊆ S, X.card ≤ (X.biUnion L).card) :
    ∃ d : V → α, (∀ i ∈ S, d i ∈ L i) ∧ ∀ i ∈ S, ∀ j ∈ S, d i = d j → i = j := by
  classical
  have := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i : {x // x ∈ S} => L i.1)).mp
    (by
      intro s
      have h1 := h (s.map (Function.Embedding.subtype _)) (by
        intro x hx
        rw [mem_map] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact y.2)
      rw [card_map] at h1
      refine le_trans h1 (card_le_card ?_)
      intro a ha
      rw [mem_biUnion] at ha ⊢
      obtain ⟨x, hx, hax⟩ := ha
      rw [mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, hy, hax⟩)
  obtain ⟨f, hf1, hf2⟩ := this
  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else a0, ?_, ?_⟩
  · intro i hi
    simp only [hi, dite_true]
    exact hf2 ⟨i, hi⟩
  · intro i hi j hj hij
    simp only [hi, hj, dite_true] at hij
    exact congrArg Subtype.val (hf1 hij)

/-- Failure of Hall's condition when there is no injective choice. -/
lemma hall_fail {α : Type} [DecidableEq α] (S : Finset V) (L : V → Finset α) (a0 : α)
    (h : ¬ ∃ d : V → α, (∀ i ∈ S, d i ∈ L i) ∧ ∀ i ∈ S, ∀ j ∈ S, d i = d j → i = j) :
    ∃ X ⊆ S, (X.biUnion L).card < X.card := by
  by_contra hcon
  push Not at hcon
  exact h (hall S L a0 hcon)

/-- Greedy extension of a list colouring by one vertex. -/
lemma greedy_one {W : Finset V} {L : V → Finset (Fin 8)} {d : V → Fin 8} (hd : PC G W d)
    (hl : ∀ i ∈ W, d i ∈ L i) {v : V} (hv : v ∉ W) (h : (nb G W v).card < (L v).card) :
    ∃ d' : V → Fin 8, PC G (insert v W) d' ∧ (∀ i ∈ insert v W, d' i ∈ L i) ∧ ∀ i ∈ W, d' i = d i := by
  have h1 : ((nb G W v).image d).card < (L v).card := lt_of_le_of_lt card_image_le h
  obtain ⟨a, ha, ha'⟩ := exists_mem_notMem_of_card_lt_card h1
  have key : ∀ i ∈ W, Function.update d v a i = d i := by
    intro i hi
    have : i ≠ v := by rintro rfl; exact hv hi
    exact Function.update_of_ne this _ _
  refine ⟨Function.update d v a, ?_, ?_, key⟩
  · have hva : ∀ b ∈ W, G.Adj v b → a ≠ d b := by
      intro b hb hab h
      exact ha' (mem_image.mpr ⟨b, mem_nb.mpr ⟨hb, hab⟩, h.symm⟩)
    intro x hx y hy hxy
    rcases mem_insert.mp hx with h1 | h1
    · rcases mem_insert.mp hy with h2 | h2
      · exact absurd (h1.trans h2.symm) hxy.ne
      · rw [key y h2, h1, Function.update_self]
        exact hva y h2 (h1 ▸ hxy)
    · rcases mem_insert.mp hy with h2 | h2
      · rw [key x h1, h2, Function.update_self]
        exact (hva x h1 (h2 ▸ hxy.symm)).symm
      · rw [key x h1, key y h2]; exact hd x h1 y h2 hxy
  · intro i hi
    rcases mem_insert.mp hi with h1 | h1
    · rw [h1, Function.update_self]; exact ha
    · rw [key i h1]; exact hl i h1

/-- Greedy extension when every new vertex has more choices than neighbours in the target. -/
lemma greedy {W T : Finset V} (hWT : W ⊆ T) {L : V → Finset (Fin 8)} {d : V → Fin 8} (hd : PC G W d)
    (hl : ∀ i ∈ W, d i ∈ L i) (h : ∀ v ∈ T \ W, (nb G T v).card < (L v).card) :
    ∃ d' : V → Fin 8, PC G T d' ∧ (∀ i ∈ T, d' i ∈ L i) ∧ ∀ i ∈ W, d' i = d i := by
  have key : ∀ (n : ℕ) (W : Finset V) (d : V → Fin 8), W ⊆ T → PC G W d → (∀ i ∈ W, d i ∈ L i) →
      (∀ v ∈ T \ W, (nb G T v).card < (L v).card) → (T \ W).card = n →
      ∃ d' : V → Fin 8, PC G T d' ∧ (∀ i ∈ T, d' i ∈ L i) ∧ ∀ i ∈ W, d' i = d i := by
    intro n
    induction n with
    | zero =>
      intro W d hWT hd hl h hn
      have : T = W := by
        have := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
        exact subset_antisymm this hWT
      subst this
      exact ⟨d, hd, hl, fun _ _ => rfl⟩
    | succ n ih =>
      intro W d hWT hd hl h hn
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (T \ W).card)
      have hv' := mem_sdiff.mp hv
      obtain ⟨d1, a, b, c⟩ := greedy_one hd hl hv'.2
        (lt_of_le_of_lt (card_le_card (nb_mono hWT v)) (h v hv))
      obtain ⟨d2, a', b', c'⟩ := ih (insert v W) d1 (insert_subset hv'.1 hWT) a b
        (fun u hu => h u (by
          rw [mem_sdiff, mem_insert, not_or] at hu
          exact mem_sdiff.mpr ⟨hu.1, hu.2.2⟩))
        (by
          have : T \ insert v W = (T \ W).erase v := by
            ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
          rw [this, card_erase_of_mem hv]; omega)
      exact ⟨d2, a', b', fun i hi => (c' i (mem_insert_of_mem hi)).trans (c i hi)⟩
  exact key _ W d hWT hd hl h rfl

/-- The general comparison: delete the complement of `R`, add the edges `K` on `R`, and add new
vertices `ι` with neighbourhoods `A` in `R` and mutual edges `J`. -/
lemma Host.mod (hG : Host G) {ι : Type} [Fintype ι] [DecidableEq ι] (R : Finset V)
    (K : V → V → Prop) [DecidableRel K] (hKs : ∀ a b, K a b → K b a) (hKi : ∀ a, ¬ K a a)
    (A : ι → Finset V) (J : ι → ι → Prop) [DecidableRel J] (hJs : ∀ a b, J a b → J b a)
    (hJi : ∀ a, ¬ J a a) (hcard : Fintype.card ι < (univ \ R).card)
    (hd1 : ∀ v ∈ R, (R.filter fun u => G.Adj v u ∨ K v u).card +
      (univ.filter fun i => v ∈ A i).card ≤ 9)
    (hd2 : ∀ i, (A i).card + (univ.filter (J i)).card ≤ 9)
    (hcl : ∀ (S : Finset V) (I : Finset ι), S ⊆ R → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ K a b) →
      (∀ i ∈ I, S ⊆ A i) → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → J i j) → S.card + I.card ≤ 8) :
    ∃ (c : V → Fin 8) (e : ι → Fin 8), PC G R c ∧ (∀ a ∈ R, ∀ b ∈ R, K a b → c a ≠ c b) ∧
      (∀ i, ∀ a ∈ A i, a ∈ R → c a ≠ e i) ∧ ∀ i j, J i j → e i ≠ e j := by
  classical
  let W := {v // v ∈ R} ⊕ ι
  let adj : W → W → Prop := fun a b => match a, b with
    | .inl a, .inl b => G.Adj a.1 b.1 ∨ K a.1 b.1
    | .inl a, .inr j => a.1 ∈ A j
    | .inr i, .inl b => b.1 ∈ A i
    | .inr i, .inr j => J i j
  let M : SimpleGraph W :=
    { Adj := adj
      symm := ⟨by
        rintro (a | i) (b | j) h
        · exact h.imp (fun h => h.symm) (hKs _ _)
        · exact h
        · exact h
        · exact hJs _ _ h⟩
      loopless := ⟨by
        rintro (a | i) h
        · exact h.elim (G.loopless.irrefl _) (hKi _)
        · exact hJi _ h⟩ }
  have hc1 : Fintype.card W < Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_coe]
    have := card_sdiff_add_card_eq_card (subset_univ R)
    rw [card_univ] at this
    omega
  have hL : ∀ (T : Finset W), T.card = (T.toLeft.map (Function.Embedding.subtype _)).card + T.toRight.card := by
    intro T
    rw [card_map]
    exact (card_toLeft_add_card_toRight).symm
  suffices hs : (∀ v, (nb M univ v).card ≤ 9) ∧ ∀ S, Clq M S → S.card ≤ 8 by
    obtain ⟨c, hc⟩ := hG.min W M hc1 hs.1 hs.2
    by_cases hV : Nonempty V
    · refine ⟨fun v => if hv : v ∈ R then c (.inl ⟨v, hv⟩) else 0, fun i => c (.inr i), ?_, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        simp only [ha, hb, dite_true]
        exact hc _ (mem_univ _) _ (mem_univ _) (show M.Adj (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) from Or.inl hab)
      · intro a ha b hb hab
        simp only [ha, hb, dite_true]
        exact hc _ (mem_univ _) _ (mem_univ _) (show M.Adj (.inl ⟨a, ha⟩) (.inl ⟨b, hb⟩) from Or.inr hab)
      · intro i a ha haR
        simp only [haR, dite_true]
        exact hc _ (mem_univ _) _ (mem_univ _) (show M.Adj (.inl ⟨a, haR⟩) (.inr i) from ha)
      · intro i j hij
        exact hc _ (mem_univ _) _ (mem_univ _) (show M.Adj (.inr i) (.inr j) from hij)
    · exfalso
      rw [not_nonempty_iff] at hV
      have : (univ \ R).card = 0 := by
        rw [card_eq_zero]; exact Finset.eq_empty_of_isEmpty _
      omega
  constructor
  · rintro (v | i)
    · refine le_trans ?_ (hd1 v.1 v.2)
      rw [hL]
      refine Nat.add_le_add (card_le_card ?_) (card_le_card ?_)
      · intro x hx
        rw [mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [mem_toLeft, mem_nb] at hy
        exact mem_filter.mpr ⟨y.2, hy.2⟩
      · intro x hx
        rw [mem_toRight, mem_nb] at hx
        exact mem_filter.mpr ⟨mem_univ _, hx.2⟩
    · refine le_trans ?_ (hd2 i)
      rw [hL]
      refine Nat.add_le_add (card_le_card ?_) (card_le_card ?_)
      · intro x hx
        rw [mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [mem_toLeft, mem_nb] at hy
        exact hy.2
      · intro x hx
        rw [mem_toRight, mem_nb] at hx
        exact mem_filter.mpr ⟨mem_univ _, hx.2⟩
  · intro S hS
    rw [hL]
    refine hcl _ _ ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact y.2
    · intro a ha b hb hab
      rw [mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [mem_toLeft] at hx hy
      exact hS _ hx _ hy (fun h => hab (congrArg _ (Sum.inl.inj h)))
    · intro i hi a ha
      rw [mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      rw [mem_toLeft] at hx
      rw [mem_toRight] at hi
      exact hS _ hi _ hx (by simp)
    · intro i hi j hj hij
      rw [mem_toRight] at hi hj
      exact hS _ hi _ hj (fun h => hij (Sum.inr.inj h))

end basic

end BK

/- From B1.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every proper induced subgraph is `8`-colourable. -/
lemma Host.col (hG : Host G) (R : Finset V) (hR : 0 < (univ \ R).card) : ∃ c : V → Fin 8, PC G R c := by
  obtain ⟨c, -, h, -⟩ := hG.mod (ι := Empty) R (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (fun _ => ∅) (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (by simpa using hR)
    (by
      intro v _
      have : (univ.filter fun i : Empty => v ∈ (∅ : Finset V)).card = 0 := by simp
      rw [this]
      refine le_trans (card_le_card ?_) (hG.deg v)
      intro x hx
      rw [mem_filter] at hx
      exact mem_nb.mpr ⟨mem_univ _, by simpa using hx.2⟩)
    (fun i => i.elim)
    (by
      intro S I _ hS _ _
      have : I.card = 0 := by simp [Finset.eq_empty_of_isEmpty I]
      rw [this]
      exact hG.clq S (fun a ha b hb hab => by simpa using hS a ha b hb hab))
  exact ⟨c, h⟩

/-- When the list bound is attained, the exterior colours are distinct. -/
lemma Host.tight (hG : Host G) {W : Finset V} {c : V → Fin 8} {i : V}
    (h : (lst G (univ \ W) c i).card + 1 = (nb G W i).card) :
    (nb G (univ \ W) i).card + (nb G W i).card = 9 ∧
      ∀ a ∈ nb G (univ \ W) i, ∀ b ∈ nb G (univ \ W) i, c a = c b → a = b := by
  have h1 := hG.deg i
  rw [nb_univ_split W i] at h1
  have h2 : ((nb G (univ \ W) i).image c).card ≤ (nb G (univ \ W) i).card := card_image_le
  have h3 := lst_card (G := G) (univ \ W) c i
  have h4 : ((nb G (univ \ W) i).image c).card ≤ 8 := by
    have := card_le_univ ((nb G (univ \ W) i).image c); simpa using this
  have h5 : ((nb G (univ \ W) i).image c).card = (nb G (univ \ W) i).card := by omega
  refine ⟨by omega, ?_⟩
  intro a ha b hb hab
  exact card_image_iff.mp h5 (mem_coe.mpr ha) (mem_coe.mpr hb) hab

lemma Host.ne_univ_erase (v : V) : 0 < (univ \ (univ.erase v)).card := by
  refine card_pos.mpr ⟨v, ?_⟩
  simp

/-- Lemma 2.1. -/
lemma Host.l21 (hG : Host G) {F : Finset V} (hF : Clq G F) {h : V} (hhF : h ∉ F)
    (h3 : 3 ≤ (nb G F h).card) (h2 : 2 ≤ (F \ nb G F h).card)
    {c : V → Fin 8} (hc : PC G (univ.erase h) c) :
    (nb G F h).card = 3 ∧ (lst G (univ \ insert h F) c h).card = 2 ∧
    (∀ i ∈ F, lst G (univ \ insert h F) c i ⊆ F.image c) ∧
    ∀ v ∈ F, ¬ G.Adj h v →
      lst G (univ \ insert h F) c v = F.image c \ lst G (univ \ insert h F) c h := by
  set E := univ \ insert h F with hE
  set M := fun i => lst G E c i with hM
  have hne : ∀ i ∈ F, i ≠ h := fun i hi e => hhF (e ▸ hi)
  have hEc : PC G E c := hc.sub (by
    intro x hx
    rw [hE, mem_sdiff, mem_insert, not_or] at hx
    exact mem_erase.mpr ⟨hx.2.1, mem_univ _⟩)
  have hinj : ∀ a ∈ F, ∀ b ∈ F, c a = c b → a = b := by
    intro a ha b hb hab
    by_contra hne'
    exact hc a (mem_erase.mpr ⟨hne a ha, mem_univ _⟩) b (mem_erase.mpr ⟨hne b hb, mem_univ _⟩)
      (hF a ha b hb hne') hab
  have hcM : ∀ i ∈ F, c i ∈ M i := by
    intro i hi
    refine mem_lst.mpr ?_
    intro u hu hadj
    rw [hE, mem_sdiff, mem_insert, not_or] at hu
    exact hc u (mem_erase.mpr ⟨hu.2.1, mem_univ _⟩) i (mem_erase.mpr ⟨hne i hi, mem_univ _⟩) hadj.symm
  have hicard : ∀ X ⊆ F, (X.image c).card = X.card := by
    intro X hX
    exact card_image_of_injOn (fun a ha b hb hab => hinj a (hX ha) b (hX hb) hab)
  -- sizes of the lists
  have sU : ∀ u ∈ F, G.Adj h u → F.card ≤ (M u).card + 1 := by
    intro u hu hadj
    refine le_trans ?_ (hG.lst_ge (insert h F) c u)
    have : insert h (F.erase u) ⊆ nb G (insert h F) u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_nb.mpr ⟨mem_insert_self _ _, hadj.symm⟩
      · rw [mem_erase] at hx
        exact mem_nb.mpr ⟨mem_insert_of_mem hx.2, hF u hu x hx.2 (Ne.symm hx.1)⟩
    have h1 := card_le_card this
    rw [card_insert_of_notMem (fun h' => hhF (mem_of_mem_erase h')), card_erase_of_mem hu] at h1
    have := card_pos.mpr ⟨u, hu⟩
    omega
  have sV : ∀ u ∈ F, F.card ≤ (M u).card + 2 := by
    intro u hu
    have h0 := hG.lst_ge (insert h F) c u
    have : F.erase u ⊆ nb G (insert h F) u := by
      intro x hx
      rw [mem_erase] at hx
      exact mem_nb.mpr ⟨mem_insert_of_mem hx.2, hF u hu x hx.2 (Ne.symm hx.1)⟩
    have h1 := card_le_card this
    rw [card_erase_of_mem hu] at h1
    change F.card ≤ (lst G (univ \ insert h F) c u).card + 2
    omega
  have sh : (nb G F h).card ≤ (M h).card + 1 := by
    refine le_trans (card_le_card (nb_mono (subset_insert _ _) h)) (hG.lst_ge (insert h F) c h)
  -- the obstruction for each colour of `h`
  have key : ∀ η ∈ M h, ∃ X ⊆ F, X.biUnion M = X.image c ∧ η ∈ X.image c ∧
      (∀ v ∈ X, ¬ G.Adj h v → η ∉ M v) ∧ F.card ≤ X.card + 1 := by
    intro η hη
    have hfail : ¬ ∃ d : V → Fin 8, (∀ i ∈ F, d i ∈ if G.Adj h i then M i \ {η} else M i) ∧
        ∀ i ∈ F, ∀ j ∈ F, d i = d j → i = j := by
      rintro ⟨d, hd1, hd2⟩
      have hdM : ∀ i ∈ F, d i ∈ M i := by
        intro i hi
        have := hd1 i hi
        split_ifs at this
        · exact (mem_sdiff.mp this).1
        · exact this
      refine hG.no_ext (W := insert h F) hEc (d := fun v => if v = h then η else d v) ?_ ?_
      · intro a ha b hb hab
        rcases mem_insert.mp ha with h1 | h1
        · rcases mem_insert.mp hb with h2 | h2
          · exact absurd (h1.trans h2.symm) hab.ne
          · have := hd1 b h2
            rw [if_pos (h1 ▸ hab), mem_sdiff, mem_singleton] at this
            simp only [if_pos h1, if_neg (hne b h2)]
            exact Ne.symm this.2
        · rcases mem_insert.mp hb with h2 | h2
          · have := hd1 a h1
            rw [if_pos (h2 ▸ hab.symm), mem_sdiff, mem_singleton] at this
            simp only [if_pos h2, if_neg (hne a h1)]
            exact this.2
          · simp only [if_neg (hne a h1), if_neg (hne b h2)]
            exact fun h' => hab.ne (hd2 a h1 b h2 h')
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp only [if_true]; exact hη
        · simp only [hne i hi, if_false]; exact hdM i hi
    obtain ⟨X, hXF, hX⟩ := hall_fail F _ 0 hfail
    have e1 : X.biUnion M ⊆ insert η (X.biUnion fun i => if G.Adj h i then M i \ {η} else M i) := by
      intro a ha
      rw [mem_biUnion] at ha
      obtain ⟨i, hi, ha⟩ := ha
      by_cases haη : a = η
      · exact haη ▸ mem_insert_self _ _
      · refine mem_insert_of_mem (mem_biUnion.mpr ⟨i, hi, ?_⟩)
        split_ifs
        · exact mem_sdiff.mpr ⟨ha, by simpa using haη⟩
        · exact ha
    have e2 : X.image c ⊆ X.biUnion M := by
      intro a ha
      rw [mem_image] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      exact mem_biUnion.mpr ⟨i, hi, hcM i (hXF hi)⟩
    have e3 := hicard X hXF
    have e4 := card_le_card e2
    have hη1 : η ∉ X.biUnion fun i => if G.Adj h i then M i \ {η} else M i := by
      intro h'
      rw [insert_eq_of_mem h'] at e1
      have := card_le_card e1
      omega
    have hη2 : η ∈ X.biUnion M := by
      by_contra h'
      have : X.biUnion M ⊆ X.biUnion fun i => if G.Adj h i then M i \ {η} else M i := by
        intro a ha
        rcases mem_insert.mp (e1 ha) with rfl | h''
        · exact absurd ha h'
        · exact h''
      have := card_le_card this
      omega
    have e5 : X.image c = X.biUnion M := by
      refine eq_of_subset_of_card_le e2 ?_
      have := card_le_card e1
      rw [card_insert_of_notMem hη1] at this
      omega
    refine ⟨X, hXF, e5.symm, e5 ▸ hη2, ?_, ?_⟩
    · intro v hv hadj h'
      exact hη1 (mem_biUnion.mpr ⟨v, hv, by rw [if_neg hadj]; exact h'⟩)
    · obtain ⟨u, hu, hηu⟩ := mem_biUnion.mp hη2
      have hadj : G.Adj h u := by
        by_contra hadj
        exact hη1 (mem_biUnion.mpr ⟨u, hu, by rw [if_neg hadj]; exact hηu⟩)
      have h1 : M u ⊆ X.image c := e5 ▸ subset_biUnion_of_mem M hu
      have := card_le_card h1
      have := sU u (hXF hu) hadj
      omega
  choose! X hXF hX1 hX2 hX3 hX4 using key
  -- the smallest obstruction
  obtain ⟨X0, h0F, h0c, h01, h0s⟩ : ∃ X0 ⊆ F, F.card ≤ X0.card + 1 ∧ X0.biUnion M ⊆ X0.image c ∧
      ∀ η ∈ M h, X0 ⊆ X η := by
    by_cases hall : ∀ η ∈ M h, X η = F
    · obtain ⟨η, hη⟩ := card_pos.mp (by omega : 0 < (M h).card)
      refine ⟨F, Subset.refl _, by omega, ?_, fun η hη => (hall η hη).symm ▸ Subset.refl _⟩
      have := hX1 η hη
      rw [hall η hη] at this
      exact this.subset
    · push Not at hall
      obtain ⟨η0, hη0, hne0⟩ := hall
      refine ⟨X η0, hXF η0 hη0, hX4 η0 hη0, (hX1 η0 hη0).subset, ?_⟩
      intro η hη
      have c0 : (X η0).card < F.card := card_lt_card
        ((hXF η0 hη0).ssubset_of_ne hne0)
      -- a common neighbour of `h`
      obtain ⟨u, hu⟩ : ((nb G F h) ∩ (X η0 ∩ X η)).Nonempty := by
        rw [← card_pos]
        have a1 := card_sdiff_add_card_eq_card (hXF η0 hη0)
        have a2 := card_sdiff_add_card_eq_card (hXF η hη)
        have a3 := hX4 η0 hη0
        have a4 := hX4 η hη
        have a5 : nb G F h ⊆ ((nb G F h) ∩ (X η0 ∩ X η)) ∪ ((F \ X η0) ∪ (F \ X η)) := by
          intro x hx
          have hxF := nb_sub F h hx
          simp only [mem_union, mem_inter, mem_sdiff]
          tauto
        have a6 := card_le_card a5
        have a7 := card_union_le ((nb G F h) ∩ (X η0 ∩ X η)) ((F \ X η0) ∪ (F \ X η))
        have a8 := card_union_le (F \ X η0) (F \ X η)
        omega
      rw [mem_inter, mem_inter, mem_nb] at hu
      obtain ⟨⟨huF, hadj⟩, hu0, hu1⟩ := hu
      have b1 : M u ⊆ (X η0).image c := hX1 η0 hη0 ▸ subset_biUnion_of_mem M hu0
      have b2 : M u ⊆ (X η).image c := hX1 η hη ▸ subset_biUnion_of_mem M hu1
      have b3 : M u = (X η0).image c := by
        refine eq_of_subset_of_card_le b1 ?_
        rw [hicard _ (hXF η0 hη0)]
        have := sU u huF hadj
        omega
      intro x hx
      have : c x ∈ (X η).image c := b2 (b3 ▸ mem_image_of_mem c hx)
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this
      rw [← hinj y (hXF η hη hy) x (hXF η0 hη0 hx) hyx]
      exact hy
  obtain ⟨η1, hη1⟩ := card_pos.mp (by omega : 0 < (M h).card)
  have hhS : M h ⊆ F.image c := fun η hη => image_subset_image (hXF η hη) (hX2 η hη)
  have m0 := card_sdiff_add_card_eq_card h0F
  have hSc := hicard F (Subset.refl _)
  -- vertices of `X0` that `h` misses
  have hV0 : ∀ v ∈ X0, ¬ G.Adj h v → (M h).card = 2 ∧ (nb G F h).card = 3 ∧
      M v = F.image c \ M h := by
    intro v hv hadj
    have a1 : M v ⊆ F.image c \ M h := by
      intro a ha
      refine mem_sdiff.mpr ⟨?_, fun ha' => hX3 a ha' v (h0s a ha' hv) hadj ha⟩
      exact image_subset_image h0F (h01 (mem_biUnion.mpr ⟨v, hv, ha⟩))
    have a2 := card_le_card a1
    have a3 := card_sdiff_add_card_eq_card hhS
    have a4 := sV v (h0F hv)
    refine ⟨by omega, by omega, eq_of_subset_of_card_le a1 (by omega)⟩
  obtain ⟨v0, hv0, hv0'⟩ : ∃ v ∈ X0, ¬ G.Adj h v := by
    by_contra hcon
    push Not at hcon
    have : X0 ⊆ nb G F h := fun x hx => mem_nb.mpr ⟨h0F hx, hcon x hx⟩
    have := card_le_card this
    have := card_sdiff_add_card_eq_card (nb_sub (G := G) F h)
    omega
  obtain ⟨r1, r2, r3⟩ := hV0 v0 hv0 hv0'
  -- the possible missing vertex of `X0`
  have hmiss : ∀ x ∈ F, x ∉ X0 → G.Adj h x ∧ M x ⊆ F.image c := by
    intro x hx hx0
    have a1 : c x ∉ M v0 := by
      intro h'
      obtain ⟨y, hy, hyx⟩ := mem_image.mp (h01 (mem_biUnion.mpr ⟨v0, hv0, h'⟩))
      exact hx0 (hinj y (h0F hy) x hx hyx ▸ hy)
    have a2 : c x ∈ M h := by
      by_contra h'
      exact a1 (r3 ▸ mem_sdiff.mpr ⟨mem_image_of_mem c hx, h'⟩)
    have a3 : x ∈ X (c x) := by
      obtain ⟨y, hy, hyx⟩ := mem_image.mp (hX2 _ a2)
      exact hinj y (hXF _ a2 hy) x hx hyx ▸ hy
    have a4 : G.Adj h x := by
      by_contra hadj
      exact hX3 _ a2 x a3 hadj (hcM x hx)
    refine ⟨a4, ?_⟩
    intro ζ hζ
    by_contra hζS
    refine hG.no_ext (W := insert h F) hEc
      (d := fun v => if v = h then c x else if v = x then ζ else c v) ?_ ?_
    · have b1 : ∀ v ∈ F, c x ≠ if v = x then ζ else c v := by
        intro v hv
        split_ifs with e
        · intro h'
          exact hζS (h' ▸ mem_image_of_mem c hx)
        · exact fun h' => e (hinj x hx v hv h').symm
      intro a ha b hb hab
      rcases mem_insert.mp ha with h1 | h1
      · rcases mem_insert.mp hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hab.ne
        · simp only [if_pos h1, if_neg (hne b h2)]
          exact b1 b h2
      · rcases mem_insert.mp hb with h2 | h2
        · simp only [if_pos h2, if_neg (hne a h1)]
          exact (b1 a h1).symm
        · simp only [if_neg (hne a h1), if_neg (hne b h2)]
          split_ifs with e1 e2 e2
          · exact absurd (e1.trans e2.symm) hab.ne
          · exact fun h' => hζS (h' ▸ mem_image_of_mem c h2)
          · exact fun h' => hζS (h' ▸ mem_image_of_mem c h1)
          · exact fun h' => hab.ne (hinj a h1 b h2 h')
    · intro i hi
      rcases mem_insert.mp hi with h1 | h1
      · simp only [if_pos h1]; rw [h1]; exact a2
      · simp only [if_neg (hne i h1)]
        split_ifs with e
        · rw [e]; exact hζ
        · exact hcM i h1
  refine ⟨r2, r1, ?_, ?_⟩
  · intro i hi
    by_cases hi0 : i ∈ X0
    · intro a ha
      exact image_subset_image h0F (h01 (mem_biUnion.mpr ⟨i, hi0, ha⟩))
    · exact (hmiss i hi hi0).2
  · intro v hv hadj
    by_cases hv0 : v ∈ X0
    · exact (hV0 v hv0 hadj).2.2
    · exact absurd (hmiss v hv hv0).1 hadj

/-- The counting part of Lemma 2.1. -/
lemma Host.l21c (hG : Host G) {F : Finset V} (hF : Clq G F) {h : V} (hhF : h ∉ F)
    (h3 : 3 ≤ (nb G F h).card) (h2 : 2 ≤ (F \ nb G F h).card) : (nb G F h).card = 3 := by
  obtain ⟨c, hc⟩ := hG.col (univ.erase h) (Host.ne_univ_erase h)
  exact (hG.l21 hF hhF h3 h2 hc).1

/-- Lemma 2.2, extension part. -/
lemma Host.l22e (hG : Host G) {U C : Finset V} (hC : C ⊆ U)
    (hu : ∀ u ∈ C, ∀ v ∈ U, v ≠ u → G.Adj u v) (h2 : 2 ≤ C.card) {c : V → Fin 8}
    {B' : Finset V} (hB : B' ⊆ U \ C) {d : V → Fin 8} (hd : PC G B' d)
    (hl : ∀ i ∈ B', d i ∈ lst G (univ \ U) c i) :
    ∃ d' : V → Fin 8, PC G (U \ C) d' ∧ (∀ i ∈ U \ C, d' i ∈ lst G (univ \ U) c i) ∧
      ∀ i ∈ B', d' i = d i := by
  refine greedy hB hd hl ?_
  intro v hv
  have hv1 := mem_sdiff.mp (mem_sdiff.mp hv).1
  have h1 := hG.lst_ge U c v
  have h2' := nb_split (G := G) (U \ C) U sdiff_subset v
  have h3 : U \ (U \ C) = C := by
    rw [sdiff_sdiff_right_self]; exact inter_eq_right.mpr hC
  rw [h3] at h2'
  have h4 : nb G C v = C := by
    ext x
    rw [mem_nb]
    refine ⟨fun h => h.1, fun hx => ⟨hx, (hu x hx v hv1.1 ?_).symm⟩⟩
    rintro rfl
    exact hv1.2 hx
  rw [h4] at h2'
  omega

/-- Lemma 2.2, consequences of a repeated colour. -/
lemma Host.l22 (hG : Host G) {U C : Finset V} (hC : C ⊆ U)
    (hu : ∀ u ∈ C, ∀ v ∈ U, v ≠ u → G.Adj u v) {c : V → Fin 8}
    (hc : PC G (univ \ U) c) {d : V → Fin 8} (hd : PC G (U \ C) d)
    (hl : ∀ i ∈ U \ C, d i ∈ lst G (univ \ U) c i) {p q : V} (hp : p ∈ U \ C) (hq : q ∈ U \ C)
    (hpq : p ≠ q) (he : d p = d q) :
    (∀ u ∈ C, (lst G (univ \ U) c u).card + 2 = U.card) ∧
    (∀ u ∈ C, ∀ u' ∈ C, lst G (univ \ U) c u = lst G (univ \ U) c u') ∧
    (∀ u ∈ C, ∀ v ∈ U \ C, d v ∈ lst G (univ \ U) c u) ∧
    ∀ p' ∈ U \ C, ∀ q' ∈ U \ C, p' ≠ q' → d p' = d q' → (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p) := by
  set B := U \ C with hB
  set M := fun i => lst G (univ \ U) c i with hM
  set D := B.image d with hD
  have hBC : B.card + C.card = U.card := card_sdiff_add_card_eq_card hC
  have hDp : D = (B.erase p).image d := by
    refine subset_antisymm ?_ (image_subset_image (erase_subset _ _))
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    by_cases hxp : x = p
    · rw [hxp, he]; exact mem_image_of_mem d (mem_erase.mpr ⟨hpq.symm, hq⟩)
    · exact mem_image_of_mem d (mem_erase.mpr ⟨hxp, hx⟩)
  have hD1 : D.card + 1 ≤ B.card := by
    have h1 : D.card ≤ (B.erase p).card := hDp ▸ card_image_le
    rw [card_erase_of_mem hp] at h1
    have := card_pos.mpr ⟨p, hp⟩
    omega
  have sC : ∀ u ∈ C, U.card ≤ (M u).card + 2 := by
    intro u hu'
    have h1 := hG.lst_ge U c u
    have h2 : U.erase u ⊆ nb G U u := by
      intro x hx
      rw [mem_erase] at hx
      exact mem_nb.mpr ⟨hx.2, hu u hu' x hx.2 hx.1⟩
    have h3 := card_le_card h2
    rw [card_erase_of_mem (hC hu')] at h3
    change U.card ≤ (lst G (univ \ U) c u).card + 2
    omega
  have hfail : ¬ ∃ f : V → Fin 8, (∀ i ∈ C, f i ∈ M i \ D) ∧ ∀ i ∈ C, ∀ j ∈ C, f i = f j → i = j := by
    rintro ⟨f, hf1, hf2⟩
    refine hG.no_ext (W := U) hc (d := fun v => if v ∈ C then f v else d v) ?_ ?_
    · intro a ha b hb hab
      by_cases h1 : a ∈ C
      · by_cases h2 : b ∈ C
        · simp only [if_pos h1, if_pos h2]
          exact fun h => hab.ne (hf2 a h1 b h2 h)
        · simp only [if_pos h1, if_neg h2]
          intro h
          exact (mem_sdiff.mp (hf1 a h1)).2 (h ▸ mem_image_of_mem d (mem_sdiff.mpr ⟨hb, h2⟩))
      · by_cases h2 : b ∈ C
        · simp only [if_neg h1, if_pos h2]
          intro h
          exact (mem_sdiff.mp (hf1 b h2)).2 (h ▸ mem_image_of_mem d (mem_sdiff.mpr ⟨ha, h1⟩))
        · simp only [if_neg h1, if_neg h2]
          exact hd a (mem_sdiff.mpr ⟨ha, h1⟩) b (mem_sdiff.mpr ⟨hb, h2⟩) hab
    · intro i hi
      by_cases h1 : i ∈ C
      · simp only [if_pos h1]; exact (mem_sdiff.mp (hf1 i h1)).1
      · simp only [if_neg h1]; exact hl i (mem_sdiff.mpr ⟨hi, h1⟩)
  obtain ⟨X, hXC, hX⟩ := hall_fail C _ 0 hfail
  have r1 : ∀ u ∈ C, (M u).card ≤ (M u \ D).card + (M u ∩ D).card := by
    intro u _; rw [card_sdiff_add_card_inter]
  have r2 : ∀ u, (M u ∩ D).card ≤ D.card := fun u => card_le_card inter_subset_right
  have hXeq : X = C := by
    obtain ⟨u, hu'⟩ := card_pos.mp (by omega : 0 < X.card)
    have h1 := card_le_card (subset_biUnion_of_mem (fun i => M i \ D) hu')
    have h2 := r1 u (hXC hu')
    have h3 := r2 u
    have h4 := sC u (hXC hu')
    refine eq_of_subset_of_card_le hXC ?_
    omega
  subst hXeq
  have main : ∀ u ∈ X, M u \ D = X.biUnion (fun i => M i \ D) ∧ M u ∩ D = D ∧
      (M u).card + 2 = U.card ∧ D.card + 1 = B.card := by
    intro u hu'
    have h0 := subset_biUnion_of_mem (fun i => M i \ D) hu'
    have h1 := card_le_card h0
    have h2 := r1 u hu'
    have h3 := r2 u
    have h4 := sC u hu'
    have h5 := card_sdiff_add_card_inter (M u) D
    refine ⟨eq_of_subset_of_card_le h0 (by omega), eq_of_subset_of_card_le inter_subset_right (by omega),
      by omega, by omega⟩
  have hform : ∀ u ∈ X, M u = X.biUnion (fun i => M i \ D) ∪ D := by
    intro u hu'
    obtain ⟨h1, h2, -, -⟩ := main u hu'
    calc M u = (M u \ D) ∪ (M u ∩ D) := (sdiff_union_inter _ _).symm
      _ = _ := by rw [h1, h2]
  refine ⟨fun u hu' => (main u hu').2.2.1, fun u hu' u' hu'' => (hform u hu').trans (hform u' hu'').symm,
    ?_, ?_⟩
  · intro u hu' v hv
    change d v ∈ M u
    rw [hform u hu']
    exact mem_union_right _ (mem_image_of_mem d hv)
  · intro p' hp' q' hq' hne' he'
    obtain ⟨u, hu'⟩ := card_pos.mp (by omega : 0 < X.card)
    have hDc := (main u hu').2.2.2
    by_contra hcon
    -- two vertices of `B - p` with the same colour
    obtain ⟨z, w, hz, hw, hzw, hzw'⟩ : ∃ z w, z ∈ B.erase p ∧ w ∈ B.erase p ∧ z ≠ w ∧ d z = d w := by
      by_cases h1 : p' = p
      · refine ⟨q', q, mem_erase.mpr ⟨h1 ▸ hne'.symm, hq'⟩, mem_erase.mpr ⟨hpq.symm, hq⟩, ?_, ?_⟩
        · rintro rfl; exact hcon (Or.inl ⟨h1, rfl⟩)
        · rw [← he', h1, he]
      · by_cases h2 : q' = p
        · refine ⟨p', q, mem_erase.mpr ⟨h1, hp'⟩, mem_erase.mpr ⟨hpq.symm, hq⟩, ?_, ?_⟩
          · rintro rfl; exact hcon (Or.inr ⟨rfl, h2⟩)
          · rw [he', h2, he]
        · exact ⟨p', q', mem_erase.mpr ⟨h1, hp'⟩, mem_erase.mpr ⟨h2, hq'⟩, hne', he'⟩
    have hDz : D = ((B.erase p).erase z).image d := by
      rw [hDp]
      refine subset_antisymm ?_ (image_subset_image (erase_subset _ _))
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      by_cases hxp : x = z
      · rw [hxp, hzw']; exact mem_image_of_mem d (mem_erase.mpr ⟨hzw.symm, hw⟩)
      · exact mem_image_of_mem d (mem_erase.mpr ⟨hxp, hx⟩)
    have h1 : D.card ≤ ((B.erase p).erase z).card := by
      conv_lhs => rw [hDz]
      exact card_image_le
    rw [card_erase_of_mem hz, card_erase_of_mem hp] at h1
    have := card_pos.mpr ⟨z, hz⟩
    rw [card_erase_of_mem hp] at this
    omega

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

lemma l311 {s : State G} (hG : Host G) (hs : s.Primary)
    {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V} (hJ : Critical4 J S)
    (hJG : J ≤ G) (hS : S ⊆ s.left) {x : V} (hx : x ∈ S) (rx : s.ReleasableLeft x) :
    let A := s.left.filter (fun y => s.ReleasableLeft y ∧ nb G s.right y = nb G s.right x)
    Clq G A ∧ (A \ S).card ≤ 1 ∧
      ((∃ z ∈ A ∩ S, (nb J S z).card = 5) → A ⊆ S) := by
  let A := s.left.filter (fun y => s.ReleasableLeft y ∧ nb G s.right y = nb G s.right x)
  have hA : ∀ y ∈ A, y ∈ s.left ∧ s.ReleasableLeft y ∧ nb G s.right y = nb G s.right x :=
    fun _ h => mem_filter.mp h
  have hsub z (hz : z ∈ A ∩ S) : A \ S ⊆ nb G s.left z \ nb J S z := by
    intro y hy
    obtain ⟨hyA, hyS⟩ := mem_sdiff.mp hy
    obtain ⟨hzA, hzS⟩ := mem_inter.mp hz
    have hne : z ≠ y := fun e => hyS (e ▸ hzS)
    have haj := l311_adj_of_shared hG hs hJ hJG hS hzS (hA y hyA).1 hne (hA z hzA).2.1
      (hA y hyA).2.1 ((hA z hzA).2.2.trans (hA y hyA).2.2.symm)
    exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨(hA y hyA).1, haj⟩, fun h => hyS (mem_nb.mp h).1⟩
  have lim z (hz : z ∈ A ∩ S) : (A \ S).card + (nb J S z).card ≤ 5 := by
    have h1 := card_le_card (hsub z hz)
    have h2 : nb J S z ⊆ nb G s.left z := fun _ h => mem_nb.mpr ⟨hS (mem_nb.mp h).1, hJG (mem_nb.mp h).2⟩
    have he := card_sdiff_add_card_eq_card h2
    have hL := (hA z (mem_inter.mp hz).1).1
    have hr := (hA z (mem_inter.mp hz).1).2.1
    have h5 := (releasable_support hG hs hL hr).2.2.1
    omega
  have hxA : x ∈ A := mem_filter.mpr ⟨hS hx, rx, rfl⟩
  have h4 := hJ.min_degree hx
  have hl := lim x (mem_inter.mpr ⟨hxA, hx⟩)
  have h1 : (A \ S).card ≤ 1 := by omega
  refine ⟨?_, h1, ?_⟩
  · intro y hy z hz hne
    have adj {y z : V} (hy : y ∈ A) (hz : z ∈ A) (hyS : y ∈ S) (hne : y ≠ z) : G.Adj y z :=
      l311_adj_of_shared hG hs hJ hJG hS hyS (hA z hz).1 hne (hA y hy).2.1 (hA z hz).2.1
        ((hA y hy).2.2.trans (hA z hz).2.2.symm)
    by_cases hyS : y ∈ S
    · exact adj hy hz hyS hne
    · by_cases hzS : z ∈ S
      · exact (adj hz hy hzS hne.symm).symm
      · exact False.elim (hne (card_le_one.mp h1 y (mem_sdiff.mpr ⟨hy, hyS⟩) z (mem_sdiff.mpr ⟨hz, hzS⟩)))
  · rintro ⟨z, hz, h5⟩ y hy
    by_contra hn
    have hpos : 0 < (A \ S).card := card_pos.mpr ⟨y, mem_sdiff.mpr ⟨hy, hn⟩⟩
    have := lim z hz
    omega

end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]

namespace Detachable

variable {J} {S E D : Finset U} {u v : U}

end Detachable

/-- The high components of a finite graph are cliques. -/
def HighComponents {M : Type} [Fintype M] (A : SimpleGraph M) [DecidableRel A.Adj] : Prop :=
  ∀ a b c, A.degree a = 5 → A.degree b = 5 → A.degree c = 5 →
    a ≠ c → A.Adj a b → A.Adj b c → A.Adj a c

end

end BK

namespace BK

open Finset

namespace OreForm

end OreForm

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma o5_degree (i : Fin 9) :
    o5Graph.degree i = if i.val < 2 then 5 else 4 := by
  revert i
  decide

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

private lemma o5_triangle_contacts : ∀ i : Fin 9, 2 ≤ i.val → i.val < 5 →
    o5Graph.Adj 0 i ∧ o5Graph.Adj 1 i := by decide

private lemma o5_four_clique : ∀ i j : Fin 9, 5 ≤ i.val → 5 ≤ j.val → i ≠ j →
    o5Graph.Adj i j := by decide

theorem l64_induced {G : SimpleGraph V} [DecidableRel G.Adj] (hG : Host G)
    {s : State G} (hs : s.Primary) {J : SimpleGraph V} [DecidableRel J.Adj]
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (h : O5Copy J S)
    (hShare : ∀ x y, x ∈ s.left → y ∈ s.left →
      s.ReleasableLeft x → s.ReleasableLeft y → G.Adj x y →
      nb G s.right x = nb G s.right y) :
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ J.Adj u v := by
  classical
  let f := (BK.O5Copy.vertices h)
  have props (i : Fin 9) := s.critical_degrees hG hs hJ hJG hS (h.mem i)
  have high (i : Fin 9) (hi : i.val < 2) :
      s.ReleasableLeft (f i) ∧ nb J S (f i) = nb G s.left (f i) := by
    apply (props i).2.2.2.2.1
    rw [h.degree i,if_pos hi]
  have h0 := high 0 (by decide)
  have h1 := high 1 (by decide)
  have noJ : ¬ J.Adj (f 0) (f 1) := fun he =>
    (by decide : ¬ o5Graph.Adj 0 1) (((BK.O5Copy.adj h) 0 1).mp he)
  have noG : ¬ G.Adj (f 0) (f 1) := by
    intro ha
    exact noJ (mem_nb.mp (h0.2.symm ▸ mem_nb.mpr ⟨hS (h.mem 1),ha⟩)).2
  have lowT (i : Fin 9) (hi : 2 ≤ i.val) (hj : i.val < 5) : ¬ s.ReleasableLeft (f i) := by
    intro hr
    obtain ⟨e0,e1⟩ := o5_triangle_contacts i hi hj
    have a0 := hShare _ _ (hS (h.mem 0)) (hS (h.mem i)) h0.1 hr (hJG (((BK.O5Copy.adj h) _ _).mpr e0))
    have a1 := hShare _ _ (hS (h.mem 1)) (hS (h.mem i)) h1.1 hr (hJG (((BK.O5Copy.adj h) _ _).mpr e1))
    have hC := (State.l311 hG hs hJ hJG hS (h.mem 0) h0.1).1
    exact noG (hC _ (mem_filter.mpr ⟨hS (h.mem 0),h0.1,rfl⟩) _
      (mem_filter.mpr ⟨hS (h.mem 1),h1.1,a1.trans a0.symm⟩)
      (fun he => (by decide : (0 : Fin 9) ≠ 1) (f.injective he)))
  have small (i j : Fin 9) (hi : i.val < 5) (ha : G.Adj (f i) (f j)) : J.Adj (f i) (f j) := by
    by_cases he : i.val < 2
    · exact (mem_nb.mp ((high i he).2.symm ▸ mem_nb.mpr ⟨hS (h.mem j),ha⟩)).2
    · have hmem : f j ∈ nb G (ordinary G s.left) (f i) := mem_nb.mpr ⟨(props j).1,ha⟩
      exact (mem_nb.mp ((props i).2.2.2.2.2 (lowT i (by omega) hi) ▸ hmem)).2
  intro u hu v hv
  obtain ⟨i,rfl⟩ := h.exists_vertex hu
  obtain ⟨j,rfl⟩ := h.exists_vertex hv
  refine ⟨fun ha => ?_,fun he => hJG he⟩
  by_cases hi : i.val < 5
  · exact small i j hi ha
  by_cases hj : j.val < 5
  · exact (small j i hj ha.symm).symm
  exact ((BK.O5Copy.adj h) i j).mpr (o5_four_clique i j (by omega) (by omega) (fun he => ha.ne (congrArg f he)))

section Reduced

variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

end State

lemma l66_preserve {Y : Finset V} {x : V} (hx : x ∈ ordinary G Y) :
    red G (Y.erase x) = red G Y ∪ red G ((ordinary G Y).erase x) := by
  have h := (red_sdiff_ordinary (G := G) (show {x} ⊆ ordinary G Y from singleton_subset_iff.mpr hx)).1
  simpa only [sdiff_singleton_eq_erase] using h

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

lemma Host.l64_equal_exterior_colors (hG : Host G) {F : Finset V} (hF : Five G F)
    {z x y : V} (hz : z ∉ F) (hx : x ∈ F) (hy : y ∈ F)
    (hzx : ¬ G.Adj z x) (hzy : ¬ G.Adj z y)
    (h3 : 3 ≤ (nb G F z).card) (h2 : 2 ≤ (F \ nb G F z).card)
    {c : V → Fin 8} (hc : PC G (univ.erase z) c) :
    let H := univ \ insert z F
    (nb G H x).image c = (nb G H y).image c ∧ ((nb G H x).image c).card = 5 := by
  intro H
  obtain ⟨_,hz2,_,hmiss⟩ := hG.l21 hF.1 hz h3 h2 hc
  let M := lst G H c
  have Mx : M x = F.image c \ M z := hmiss x hx hzx
  have My : M y = F.image c \ M z := hmiss y hy hzy
  have hzSub : M z ⊆ F.image c := by
    intro color hcZ
    by_contra hn
    apply hG.no_ext (W := {z}) (c := c) (d := fun _ => color)
    · simpa only [sdiff_singleton_eq_erase] using hc
    · intro a ha b hb hab
      rw [mem_singleton.mp ha,mem_singleton.mp hb] at hab
      exact (hab.ne rfl).elim
    · intro i hi
      rw [mem_singleton.mp hi]
      apply mem_lst.mpr
      intro w hw hzw he
      by_cases hwF : w ∈ F
      · exact hn (mem_image.mpr ⟨w,hwF,he⟩)
      · have hwZ : w ≠ z := fun he => (mem_sdiff.mp hw).2 (mem_singleton.mpr he)
        have hwH : w ∈ H := mem_sdiff.mpr ⟨mem_univ _,by simp [hwZ,hwF]⟩
        exact (mem_lst.mp hcZ) w hwH hzw he
  have hF5 : (F.image c).card = 5 := by
    rw [← hF.2]
    apply card_image_of_injOn
    intro u hu v hv he
    by_contra hn
    exact hc u (mem_erase.mpr ⟨fun e => hz (e ▸ hu),mem_univ _⟩)
      v (mem_erase.mpr ⟨fun e => hz (e ▸ hv),mem_univ _⟩) (hF.1 _ hu _ hv hn) he
  have hMx : (M x).card = 3 := by
    change (M z).card = 2 at hz2
    rw [Mx,card_sdiff_of_subset hzSub,hF5,hz2]
  have hcEq : (nb G H x).image c = (nb G H y).image c := by
    have he := Mx.trans My.symm
    change univ \ (nb G H x).image c = univ \ (nb G H y).image c at he
    ext a
    have hh := congrArg (fun (U : Finset (Fin 8)) => a ∈ U) he
    apply not_iff_not.mp
    simpa only [mem_sdiff,mem_univ,true_and] using Iff.of_eq hh
  have hcard := lst_card (G := G) H c x
  change (M x).card = _ at hcard
  have hh : ((nb G H x).image c).card ≤ 8 := by
    simpa using card_le_univ ((nb G H x).image c)
  exact ⟨hcEq,by omega⟩

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

end BK

namespace BK

open Finset
open scoped BigOperators Classical

variable {α : Type} [DecidableEq α]

private lemma orderedPairCount (B C : Finset α) :
    B.card * (C.card-1) ≤ ((B ×ˢ C).filter fun w => w.1 ≠ w.2).card := by
  let D := (B ×ˢ C).filter fun w => w.1 = w.2
  have hInj : Set.InjOn Prod.fst (D : Set (α × α)) := by
    intro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    obtain ⟨_,hab⟩ := mem_filter.mp ha
    obtain ⟨_,hcd⟩ := mem_filter.mp hc
    exact Prod.ext h (hab.symm.trans (h.trans hcd))
  have hSubset : D.image Prod.fst ⊆ B := by
    intro a ha
    obtain ⟨⟨b,c⟩,hv,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp (mem_filter.mp hv).1).1
  have hD := card_le_card hSubset
  rw [card_image_of_injOn hInj] at hD
  have hSum := card_filter_add_card_filter_not
    (s := B ×ˢ C) (p := fun w : α × α => w.1 = w.2)
  rw [card_product] at hSum
  change D.card + ((B ×ˢ C).filter fun w => w.1 ≠ w.2).card = _ at hSum
  by_cases hC : 0 < C.card
  · have hc : C.card-1+1 = C.card := by omega
    have hh := congrArg (B.card * ·) hc
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  · simp [show C.card-1 = 0 by omega]

private lemma chooseOrderedPair (D : Finset (Finset α)) (B C : Finset α)
    (hD : ∀ S ∈ D, S.card = 2) (h : 2 * D.card < B.card * (C.card-1)) :
    ∃ b ∈ B, ∃ c ∈ C, b ≠ c ∧ ({b,c} : Finset α) ∉ D := by
  let bad (S : Finset α) := (S ×ˢ S).filter fun w => w.1 ≠ w.2
  have hBad (S : Finset α) (hS : S ∈ D) : (bad S).card ≤ 2 := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hD S hS)
    have hSub : bad {a,b} ⊆ {(a,b),(b,a)} := by
      intro ⟨u,v⟩ hv
      simp only [bad,mem_filter,mem_product,mem_insert,mem_singleton] at hv ⊢
      obtain ⟨⟨rfl | rfl,rfl | rfl⟩,hNe⟩ := hv <;> simp_all
    exact (card_le_card hSub).trans (by simp [hab])
  by_contra hn
  push Not at hn
  have cover : ((B ×ˢ C).filter fun w => w.1 ≠ w.2) ⊆ D.biUnion bad := by
    intro ⟨b,c⟩ hm
    simp only [mem_filter,mem_product] at hm
    exact mem_biUnion.mpr ⟨{b,c},hn b hm.1.1 c hm.1.2 hm.2,by simp [bad,hm.2]⟩
  have a := card_le_card cover
  have b := card_biUnion_le (s := D) (t := bad)
  have c := sum_le_sum (fun S hS => hBad S hS)
  simp only [sum_const,smul_eq_mul] at c
  have d := orderedPairCount B C
  omega

section Representatives

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure RepConfiguration (G : SimpleGraph V) [DecidableRel G.Adj] (T I K U Z : Finset V) : Prop where
  triangle : T.card = 3
  pairI : I.card = 2
  pairK : K.card = 2
  four : (U ∪ Z).card = 4
  someI : U.Nonempty
  someK : Z.Nonempty
  disjIK : Disjoint I K
  disjUZ : Disjoint U Z
  disjTP : Disjoint T (I ∪ K)
  disjTR : Disjoint T (U ∪ Z)
  disjPR : Disjoint (I ∪ K) (U ∪ Z)
  adjT : ∀ t ∈ T, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) t = T.erase t ∪ (U ∪ Z)
  adjI : ∀ i ∈ I, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) i = (I ∪ K).erase i ∪ U
  adjK : ∀ k ∈ K, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) k = (I ∪ K).erase k ∪ Z
  adjU : ∀ u ∈ U, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) u = T ∪ I
  adjZ : ∀ z ∈ Z, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) z = T ∪ K

section TriangleListSupport
open scoped BigOperators
variable {α : Type} [DecidableEq α]

private lemma triangleFirst (A : Finset α) (F : Finset (Finset α))
    (hA : 5 ≤ A.card) (hSum : ∑ S ∈ F, S.card ≤ 9) :
    ∃ a ∈ A, (F.filter fun S => a ∈ S).card ≤ 1 := by
  by_contra hn
  push Not at hn
  have lower : ∑ a ∈ A, 2 ≤ ∑ a ∈ A, (F.filter fun S => a ∈ S).card :=
    sum_le_sum fun a ha => hn a ha
  have upper : ∑ a ∈ A, (F.filter fun S => a ∈ S).card ≤ ∑ S ∈ F, S.card := by
    simp_rw [card_filter, sum_comm (s := A) (t := F)]
    exact sum_le_sum fun S _ => by
      rw [← card_filter]
      exact card_le_card fun a ha => (mem_filter.mp ha).2
  simp only [sum_const,smul_eq_mul] at lower
  omega

/-- A triangle has a list coloring that omits at least one color from each forbidden set. -/
private lemma triangleAvoid (A B C : Finset α) (F : Finset (Finset α))
    (hA : 5 ≤ A.card) (hB : 5 ≤ B.card) (hC : 5 ≤ C.card)
    (hF : ∀ S ∈ F, 2 ≤ S.card) (hF4 : F.card ≤ 4)
    (hPairs : (F.filter fun S => S.card = 2).card ≤ 3)
    (hSum : ∑ S ∈ F, S.card ≤ 9) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ S ∈ F, ¬ S ⊆ ({a,b,c} : Finset α) := by
  obtain ⟨a,ha,hFirst⟩ := triangleFirst A F hA hSum
  have firstUnique {S T : Finset α} (hS : S ∈ F) (hT : T ∈ F) (haS : a ∈ S) (haT : a ∈ T) :
      S = T := by
    have hSub : {S,T} ⊆ F.filter (a ∈ ·) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_filter.mpr ⟨hS,haS⟩
      · rw [mem_singleton.mp hu]
        exact mem_filter.mpr ⟨hT,haT⟩
    by_contra hne
    have hc := card_le_card hSub
    simp [hne] at hc
    omega
  by_cases hPair : ∃ S ∈ F, a ∈ S ∧ S.card = 2
  · obtain ⟨S,hSF,haS,hS2⟩ := hPair
    obtain ⟨u,hu⟩ : (S.erase a).Nonempty := by
      rw [← card_pos, card_erase_of_mem haS, hS2]
      decide
    have hua := (mem_erase.mp hu).1
    have S_eq : S = {a,u} := by
      symm
      apply eq_of_subset_of_card_le
      · intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl | rfl; exact haS; exact (mem_erase.mp hu).2
      · simp [hS2,hua.symm]
    let D := (F.filter fun T => T.card = 2).erase S
    have hD : D.card ≤ 2 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hSF,hS2⟩)]
      omega
    have hB' : 3 ≤ ((B.erase a).erase u).card :=
      le_trans (by omega : 3 ≤ B.card - 1 - 1)
        (Nat.le_trans (Nat.sub_le_sub_right (pred_card_le_card_erase (s := B) (a := a)) 1) (pred_card_le_card_erase (s := B.erase a) (a := u)))
    have hC' : 3 ≤ ((C.erase a).erase u).card :=
      le_trans (by omega : 3 ≤ C.card - 1 - 1)
        (Nat.le_trans (Nat.sub_le_sub_right (pred_card_le_card_erase (s := C) (a := a)) 1) (pred_card_le_card_erase (s := C.erase a) (a := u)))
    obtain ⟨b,hb,c,hc,hbc,hnot⟩ := chooseOrderedPair D ((B.erase a).erase u) ((C.erase a).erase u)
      (fun _ hT => (mem_filter.mp (mem_erase.mp hT).2).2) (by
        have hLow := Nat.mul_le_mul hB' (show 2 ≤ ((C.erase a).erase u).card - 1 by omega)
        omega)
    have hb' := mem_erase.mp (mem_erase.mp hb).2
    have hc' := mem_erase.mp (mem_erase.mp hc).2
    refine ⟨a,ha,b,hb'.2,c,hc'.2,hb'.1.symm,hc'.1.symm,hbc, ?_⟩
    intro T hTF hSub
    by_cases haT : a ∈ T
    · have ht := firstUnique hTF hSF haT haS
      have hU := hSub (ht.symm ▸ S_eq.symm ▸ (by simp : u ∈ ({a,u} : Finset α)))
      simp [hua, (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm] at hU
    · have ht : T ⊆ {b,c} := by
        intro v hv
        simpa [show v ≠ a from fun e => haT (e ▸ hv)] using hSub hv
      have he : {b,c} = T := eq_of_subset_of_card_le ht (by have := hF T hTF; simp [hbc]; omega) |>.symm
      have hT2 : T.card = 2 := by rw [← he]; simp [hbc]
      exact hnot (he.symm ▸ mem_erase.mpr ⟨fun e => haT (e.symm ▸ haS),mem_filter.mpr ⟨hTF,hT2⟩⟩)
  · let D := (F.image fun S => S.erase a).filter fun S => S.card = 2
    have hD : D.card ≤ 4 := (card_filter_le _ _).trans (card_image_le.trans hF4)
    have hB' : 4 ≤ (B.erase a).card := (by omega : 4 ≤ B.card-1).trans (pred_card_le_card_erase (s := B) (a := a))
    have hC' : 4 ≤ (C.erase a).card := (by omega : 4 ≤ C.card-1).trans (pred_card_le_card_erase (s := C) (a := a))
    obtain ⟨b,hb,c,hc,hbc,hnot⟩ := chooseOrderedPair D (B.erase a) (C.erase a)
      (fun _ hT => (mem_filter.mp hT).2) (by
        have hLow := Nat.mul_le_mul hB' (show 3 ≤ (C.erase a).card - 1 by omega)
        omega)
    have hb' := mem_erase.mp hb
    have hc' := mem_erase.mp hc
    refine ⟨a,ha,b,hb'.2,c,hc'.2,hb'.1.symm,hc'.1.symm,hbc, ?_⟩
    intro S hSF hSub
    have hss : S.erase a ⊆ {b,c} := by
      intro v hv
      exact (mem_insert.mp (hSub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    have hmin : 2 ≤ (S.erase a).card := by
      by_cases haS : a ∈ S
      · have hne : S.card ≠ 2 := fun h => hPair ⟨S,hSF,haS,h⟩
        have := hF S hSF
        rw [card_erase_of_mem haS]
        omega
      · rw [erase_eq_of_notMem haS]
        exact hF S hSF
    have he : S.erase a = {b,c} := eq_of_subset_of_card_le hss (by simpa [hbc])
    apply hnot
    exact mem_filter.mpr ⟨mem_image.mpr ⟨S,hSF,he⟩, by simp [hbc]⟩

end TriangleListSupport

private lemma triangle_lists {α : Type} [DecidableEq α] {V : Type} [DecidableEq V] (T R : Finset V)
    (L : V → Finset α) (hT : T.card = 3) (hR : R.card = 4)
    (hLT : ∀ t ∈ T, 5 ≤ (L t).card) (hLR : ∀ r ∈ R, 2 ≤ (L r).card)
    (hChoice : (∃ r ∈ R, 3 ≤ (L r).card) ∨ (∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ L u = L v))
    (defaultColor : α) :
    ∃ d : V → α, (∀ t ∈ T, d t ∈ L t) ∧ Set.InjOn d T ∧
      ∀ r ∈ R, ∃ color ∈ L r, color ∉ T.image d := by
  classical
  have pairs (r : V) (hr : r ∈ R) : ∃ S ⊆ L r, S.card = 2 :=
    exists_subset_card_eq (hLR r hr)
  choose! E hE hE2 using pairs
  have families :
      ∃ F : Finset (Finset α), (∀ S ∈ F, 2 ≤ S.card) ∧ F.card ≤ 4 ∧
        (F.filter fun S => S.card = 2).card ≤ 3 ∧ (∑ S ∈ F, S.card ≤ 9) ∧
        ∀ r ∈ R, ∃ S ∈ F, S ⊆ L r := by
    rcases hChoice with ⟨r,hr,h3⟩ | ⟨u,hu,v,hv,huv,he⟩
    · obtain ⟨D,hD,hD3⟩ := exists_subset_card_eq h3
      let F := (R.erase r).image E
      have hF2 (S : Finset α) (hS : S ∈ F) : S.card = 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact hE2 x (erase_subset _ _ hx)
      have hF3 : F.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hr,hR])
      have hDn : D ∉ F := fun hh => by have := hF2 D hh; omega
      refine ⟨insert D F, ?_, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rcases mem_insert.mp hS with rfl | hS
        · omega
        · rw [hF2 S hS]
      · rw [card_insert_of_notMem hDn]; omega
      · have hb : (insert D F).filter (fun S => S.card = 2) ⊆ F := by
          intro S hS
          obtain ⟨h1,h2⟩ := mem_filter.mp hS
          rcases mem_insert.mp h1 with rfl | hh
          · omega
          · exact hh
        exact (card_le_card hb).trans hF3
      · rw [sum_insert hDn, hD3, sum_congr rfl hF2, sum_const, smul_eq_mul]
        omega
      · intro x hx
        by_cases e : x = r
        · exact ⟨D,mem_insert_self _ _,e.symm ▸ hD⟩
        · exact ⟨E x,mem_insert_of_mem (mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩),hE x hx⟩
    · let F := (R.erase u).image E
      have hF2 (S : Finset α) (hS : S ∈ F) : S.card = 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact hE2 x (erase_subset _ _ hx)
      have hF3 : F.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hu,hR])
      refine ⟨F, fun S hS => (hF2 S hS).ge, hF3.trans (by decide),
        (card_filter_le _ _).trans hF3, ?_, ?_⟩
      · rw [sum_congr rfl hF2, sum_const, smul_eq_mul]
        omega
      · intro x hx
        by_cases e : x = u
        · exact ⟨E v,mem_image.mpr ⟨v,mem_erase.mpr ⟨huv.symm,hv⟩,rfl⟩,
            by rw [e,he]; exact hE v hv⟩
        · exact ⟨E x,mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩,hE x hx⟩
  obtain ⟨F,hF,hF4,hF3,hFsum,hFR⟩ := families
  obtain ⟨t,u,v,htu,htv,huv,rfl⟩ := card_eq_three.mp hT
  have ht : t ∈ ({t,u,v} : Finset V) := by simp
  have hu : u ∈ ({t,u,v} : Finset V) := by simp
  have hv : v ∈ ({t,u,v} : Finset V) := by simp
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hAvoid⟩ :=
    triangleAvoid (L t) (L u) (L v) F (hLT t ht) (hLT u hu) (hLT v hv) hF hF4 hF3 hFsum
  let d := fun w => if w = t then a else if w = u then b else if w = v then c else defaultColor
  have dt : d t = a := by simp [d]
  have du : d u = b := by simp [d,htu.symm]
  have dv : d v = c := by simp [d,htv.symm,huv.symm]
  refine ⟨d, ?_, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rwa [dt]
    · rwa [du]
    · rwa [dv]
  · intro w hw w' hw' hd
    simp only [mem_coe,mem_insert,mem_singleton] at hw hw'
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;>
      simp_all only [dt,du,dv,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
  · intro r hr
    obtain ⟨S,hSF,hS⟩ := hFR r hr
    obtain ⟨color,hcolor,hnot⟩ := not_subset.mp (hAvoid S hSF)
    exact ⟨color,hS hcolor, by simpa [image_insert,dt,du,dv] using hnot⟩

private lemma pair_prescription {I K : Finset V} (hI : I.card = 2) (hK : K.card = 2)
    (hd : Disjoint I K) {L : V → Finset (Fin 8)}
    (hLI : ∀ i ∈ I, 4 ≤ (L i).card) (hLK : ∀ k ∈ K, 3 ≤ (L k).card)
    {i : V} (hi : i ∈ I) {color : Fin 8} (hcolor : color ∈ L i) :
    ∃ d : V → Fin 8, (∀ v ∈ I ∪ K, d v ∈ L v) ∧ Set.InjOn d ((I ∪ K : Finset V) : Set V) ∧ d i = color := by
  let P := I ∪ K
  let M := fun u => (L u).erase color
  have hP : P.card = 4 := by rw [card_union_of_disjoint hd,hI,hK]
  have hiP : i ∈ P := mem_union_left _ hi
  obtain ⟨d,hL,hInj⟩ := hall (P.erase i) M 0 (by
    intro X hX
    by_cases h0 : X = ∅
    · simp [h0]
    by_cases hXI : ∃ u ∈ X, u ∈ I
    · obtain ⟨u,huX,huI⟩ := hXI
      have hA := card_le_card hX
      rw [card_erase_of_mem hiP,hP] at hA
      have hB := card_le_card (subset_biUnion_of_mem M huX)
      have hC := pred_card_le_card_erase (s := L u) (a := color)
      have hD := hLI u huI
      change ((L u).erase color).card ≤ _ at hB
      omega
    · have hXK : X ⊆ K := by
        intro u hu
        exact (mem_union.mp (mem_erase.mp (hX hu)).2).resolve_left (fun huI => hXI ⟨u,hu,huI⟩)
      obtain ⟨u,huX⟩ := nonempty_iff_ne_empty.mpr h0
      have hA := card_le_card hXK
      have hB := card_le_card (subset_biUnion_of_mem M huX)
      have hC := pred_card_le_card_erase (s := L u) (a := color)
      have hD := hLK u (hXK huX)
      change ((L u).erase color).card ≤ _ at hB
      omega)
  let d' := Function.update d i color
  have old {v : V} (hv : v ∈ P) (hne : v ≠ i) :
      d' v = d v ∧ d v ≠ color ∧ d v ∈ L v :=
    ⟨Function.update_of_ne hne _ _, mem_erase.mp (hL _ (mem_erase.mpr ⟨hne,hv⟩))⟩
  refine ⟨d', ?_, ?_, Function.update_self _ _ _⟩
  · intro v hv
    by_cases he : v = i
    · subst v; simpa [d'] using hcolor
    · obtain ⟨hv',_,hL'⟩ := old hv he
      rwa [hv']
  · intro v hv w hw he
    change v ∈ P at hv
    change w ∈ P at hw
    by_cases eV : v = i <;> by_cases eW : w = i
    · exact eV.trans eW.symm
    · subst v
      obtain ⟨hw',hwne,_⟩ := old hw eW
      rw [show d' i = color from Function.update_self _ _ _,hw'] at he
      exact (hwne he.symm).elim
    · subst w
      obtain ⟨hv',hvne,_⟩ := old hv eV
      rw [hv',show d' i = color from Function.update_self _ _ _] at he
      exact (hvne he).elim
    · obtain ⟨hv',_,_⟩ := old hv eV
      obtain ⟨hw',_,_⟩ := old hw eW
      rw [hv',hw'] at he
      exact hInj _ (mem_erase.mpr ⟨eV,hv⟩) _ (mem_erase.mpr ⟨eW,hw⟩) he

private lemma RepConfiguration.impossible_major {T I K U Z : Finset V}
    (h : RepConfiguration G T I K U Z) (hG : Host G) (hu2 : 2 ≤ U.card) : False := by
  classical
  let P := I ∪ K
  let R := U ∪ Z
  let W := T ∪ P ∪ R
  have adjT (t : V) (ht : t ∈ T) : nb G W t = T.erase t ∪ R := h.adjT t ht
  have adjI (i : V) (hi : i ∈ I) : nb G W i = P.erase i ∪ U := h.adjI i hi
  have adjK (k : V) (hk : k ∈ K) : nb G W k = P.erase k ∪ Z := h.adjK k hk
  have hR4 : R.card = 4 := h.four
  have hP4 : P.card = 4 := by rw [card_union_of_disjoint h.disjIK,h.pairI,h.pairK]
  have hiP : I ⊆ P := subset_union_left
  have hkP : K ⊆ P := subset_union_right
  have huR : U ⊆ R := subset_union_left
  have hzR : Z ⊆ R := subset_union_right
  have htW : T ⊆ W := subset_union_left.trans subset_union_left
  have hpW : P ⊆ W := subset_union_right.trans subset_union_left
  have hrW : R ⊆ W := subset_union_right
  have hW : 0 < W.card := by
    have ht := card_le_card htW
    have := h.triangle
    omega
  obtain ⟨c,hc⟩ := hG.col (univ \ W) (by simpa using hW)
  let L := lst G (univ \ W) c
  have hL (v : V) : (nb G W v).card ≤ (L v).card + 1 := hG.lst_ge W c v
  have hLT (t : V) (ht : t ∈ T) : 5 ≤ (L t).card := by
    have ht' := hL t
    rw [adjT t ht, card_union_of_disjoint (h.disjTR.mono_left (erase_subset _ _)),
      card_erase_of_mem ht,h.triangle,hR4] at ht'
    omega
  have hLI (i : V) (hi : i ∈ I) : 4 ≤ (L i).card := by
    have hi' := hL i
    rw [adjI i hi, card_union_of_disjoint (h.disjPR.mono (erase_subset _ _) huR),
      card_erase_of_mem (hiP hi),hP4] at hi'
    omega
  have hLK (k : V) (hk : k ∈ K) : 3 ≤ (L k).card := by
    have hk' := hL k
    rw [adjK k hk,card_union_of_disjoint (h.disjPR.mono (erase_subset _ _) hzR),
      card_erase_of_mem (hkP hk),hP4] at hk'
    have := card_pos.mpr h.someK
    omega
  let side (r : V) := if r ∈ U then I else K
  have hrNb (r : V) (hr : r ∈ R) : nb G W r = T ∪ side r := by
    rcases mem_union.mp hr with hu | hz
    · rw [show side r = I by simp [side,hu]]
      exact h.adjU r hu
    · have hn : r ∉ U := fun hu => disjoint_left.mp h.disjUZ hu hz
      rw [show side r = K by simp [side,hn]]
      exact h.adjZ r hz
  have sideP (r : V) : side r ⊆ P := by unfold side; split <;> assumption
  have side2 (r : V) : (side r).card = 2 := by unfold side; split <;> [exact h.pairI; exact h.pairK]
  have hLR (r : V) (hr : r ∈ R) : 4 ≤ (L r).card := by
    have hr' := hL r
    rw [hrNb r hr,card_union_of_disjoint (h.disjTP.mono_right (sideP r)),h.triangle,side2] at hr'
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [h.pairI]; decide : 0 < I.card)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (by simp; omega : ({u} : Finset V).card < U.card)
  have huv : u ≠ v := fun e => hvu (by simp [e])
  let remain (d : V → Fin 8) (r : V) := L r \ (side r).image d
  have minus2 (d : V → Fin 8) (r : V) :
      (L r).card ≤ (remain d r).card + 2 := by
    have h₁ := card_sdiff_add_card_inter (L r) ((side r).image d)
    have h₂ := card_le_card (inter_subset_right (s₁ := L r) (s₂ := (side r).image d))
    have h₃ : ((side r).image d).card ≤ 2 := card_image_le.trans (side2 r).le
    change (remain d r).card + _ = _ at h₁
    omega
  have chooseP : ∃ d : V → Fin 8, (∀ w ∈ P, d w ∈ L w) ∧ Set.InjOn d P ∧
      ((∃ r ∈ R, 3 ≤ (remain d r).card) ∨
        (∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧ remain d r = remain d s)) := by
    have any : ∃ d : V → Fin 8, (∀ w ∈ P, d w ∈ L w) ∧ Set.InjOn d P := by
      obtain ⟨color,hcolor⟩ := card_pos.mp (by have := hLI i hi; omega : 0 < (L i).card)
      obtain ⟨d,hd1,hd2,_⟩ := pair_prescription h.pairI h.pairK h.disjIK hLI hLK hi hcolor
      exact ⟨d,hd1,hd2⟩
    by_cases hl : ∃ r ∈ R, 5 ≤ (L r).card
    · obtain ⟨r,hr,hr5⟩ := hl
      obtain ⟨d,hd1,hd2⟩ := any
      exact ⟨d,hd1,hd2,Or.inl ⟨r,hr,by have := minus2 d r; omega⟩⟩
    push Not at hl
    by_cases he : L u = L v
    · obtain ⟨d,hd1,hd2⟩ := any
      exact ⟨d,hd1,hd2,Or.inr ⟨u,huR hu,v,huR hv,huv,by simp [remain,side,hu,hv,he]⟩⟩
    have hu4 : (L u).card = 4 := by have := hl u (huR hu); have := hLR u (huR hu); omega
    have hv4 : (L v).card = 4 := by have := hl v (huR hv); have := hLR v (huR hv); omega
    have hInter : ((L u) ∩ (L v)).card < 4 := by
      have hSub : (L u) ∩ (L v) ⊆ L u := inter_subset_left
      apply (card_lt_card (hSub.ssubset_of_ne ?_)).trans_le hu4.le
      intro eq
      apply he
      exact eq_of_subset_of_card_le (eq ▸ inter_subset_right) (by rw [hu4,hv4])
    obtain ⟨color,hcolor,houtside⟩ := exists_mem_notMem_of_card_lt_card
      (hInter.trans_le (hLI i hi))
    obtain ⟨d,hd1,hd2,hdi⟩ := pair_prescription h.pairI h.pairK h.disjIK hLI hLK hi hcolor
    have retain (r : V) (hr : r ∈ U) (hn : color ∉ L r) : 3 ≤ (remain d r).card := by
      have hmem : color ∈ (side r).image d := mem_image.mpr ⟨i,by simpa [side,hr] using hi,hdi⟩
      have hSub : L r ∩ (side r).image d ⊆ ((side r).image d).erase color := by
        intro η hη
        exact mem_erase.mpr ⟨fun e => hn (e ▸ (mem_inter.mp hη).1),(mem_inter.mp hη).2⟩
      have h₁ := card_le_card hSub
      rw [card_erase_of_mem hmem] at h₁
      have h₂ := card_sdiff_add_card_inter (L r) ((side r).image d)
      have h₃ : ((side r).image d).card ≤ 2 := card_image_le.trans (side2 r).le
      have h₄ := hLR r (huR hr)
      change (remain d r).card + _ = _ at h₂
      omega
    refine ⟨d,hd1,hd2,Or.inl ?_⟩
    by_cases hcu : color ∈ L u
    · exact ⟨v,huR hv,retain v hv (fun hcv => houtside (mem_inter.mpr ⟨hcu,hcv⟩))⟩
    · exact ⟨u,huR hu,retain u hu hcu⟩
  obtain ⟨dP,hdP,hIP,hChoice⟩ := chooseP
  let M (w : V) := if w ∈ T then L w else remain dP w
  have MR (r : V) (hr : r ∈ R) : M r = remain dP r := by
    simp [M,show r ∉ T from fun ht => disjoint_left.mp h.disjTR ht hr]
  have hChoice' : (∃ r ∈ R, 3 ≤ (M r).card) ∨ (∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ M u = M v) := by
    rcases hChoice with ⟨r,hr,h3⟩ | ⟨r,hr,s,hs,hne,he⟩
    · exact Or.inl ⟨r,hr,by rwa [MR r hr]⟩
    · exact Or.inr ⟨r,hr,s,hs,hne,by rwa [MR r hr,MR s hs]⟩
  obtain ⟨dT,hdT,hIT,hdR⟩ := triangle_lists T R M h.triangle hR4
    (fun t ht => by simpa [M,ht] using hLT t ht)
    (fun r hr => by rw [MR r hr]; have := hLR r hr; have := minus2 dP r; omega)
    hChoice' (0 : Fin 8)
  choose! dR hRmem hRnot using hdR
  let d (w : V) := if w ∈ P then dP w else if w ∈ T then dT w else dR w
  have onP (w : V) (hw : w ∈ P) : d w = dP w := by simp [d,hw]
  have onT (w : V) (hw : w ∈ T) : d w = dT w := by
    simp [d,hw,show w ∉ P from fun hwp => disjoint_left.mp h.disjTP hw hwp]
  have onR (w : V) (hw : w ∈ R) : d w = dR w := by
    simp [d,show w ∉ P from fun hwp => disjoint_left.mp h.disjPR hwp hw,
      show w ∉ T from fun hwt => disjoint_left.mp h.disjTR hwt hw]
  have pcRT (r t : V) (hr : r ∈ R) (ht : t ∈ T) : d r ≠ d t := by
    rw [onR r hr,onT t ht]
    intro he
    exact hRnot r hr (mem_image.mpr ⟨t,ht,he.symm⟩)
  have pcRP (r w : V) (hr : r ∈ R) (hw : w ∈ side r) : d r ≠ d w := by
    rw [onR r hr,onP w (sideP r hw)]
    have hm := hRmem r hr
    rw [MR r hr] at hm
    intro he
    exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨w,hw,he.symm⟩)
  apply hG.no_ext hc (d := d)
  · intro w hw v hv hwv
    have hn := mem_nb.mpr ⟨hv,hwv⟩
    simp only [W,R,P,mem_union] at hw
    rcases hw with ((ht | hi | hk) | hu | hz)
    · rw [adjT _ ht,mem_union] at hn
      rcases hn with hn | hr
      · rw [onT w ht,onT v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIT ht (mem_erase.mp hn).2 he)
      · exact (pcRT v w hr ht).symm
    · rw [adjI _ hi,mem_union] at hn
      rcases hn with hn | hr
      · rw [onP w (hiP hi),onP v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIP (hiP hi) (mem_erase.mp hn).2 he)
      · exact (pcRP v w (huR hr) (by simpa [side,hr] using hi)).symm
    · rw [adjK _ hk,mem_union] at hn
      rcases hn with hn | hr
      · rw [onP w (hkP hk),onP v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIP (hkP hk) (mem_erase.mp hn).2 he)
      · have hnu : v ∉ U := fun hva => disjoint_left.mp h.disjUZ hva hr
        exact (pcRP v w (hzR hr) (by simpa [side,hnu] using hk)).symm
    · rw [hrNb w (huR hu),mem_union] at hn
      exact hn.elim (pcRT w v (huR hu)) (pcRP w v (huR hu))
    · rw [hrNb w (hzR hz),mem_union] at hn
      exact hn.elim (pcRT w v (hzR hz)) (pcRP w v (hzR hz))
  · intro w hw
    rcases mem_union.mp hw with hTP | hR
    · rcases mem_union.mp hTP with hT | hP
      · rw [onT w hT]
        simpa [M,hT] using hdT w hT
      · rw [onP w hP]
        exact hdP w hP
    · rw [onR w hR]
      have hm := hRmem w hR
      rw [MR w hR] at hm
      exact (mem_sdiff.mp hm).1

end Representatives
end BK

namespace BK

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma packing_sep {A B : Finset V} {P Q : Finset (Finset V)}
    (hd : Disjoint A B) (ha : Anticomplete G A B)
    (hP : Packing G A P) (hQ : Packing G B Q) :
    Packing G (A ∪ B) (P ∪ Q) ∧ packValue G (A ∪ B) (P ∪ Q) =
      packValue G A P + packValue G B Q := by
  have blocks (C : Finset V) (hc : C ∈ P) (D : Finset V) (hD : D ∈ Q) :
      Disjoint C D := hd.mono (hP.inside C hc) (hQ.inside D hD)
  have hdPQ : Disjoint P Q := disjoint_left.mpr fun C hc hC => by
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [(hP.blocks C hc).2]; decide : 0 < C.card)
    exact disjoint_left.mp (blocks C hc C hC) hv hv
  constructor
  · refine (BK.Packing.mk (fun C hc => (mem_union.mp hc).elim (hP.blocks C) (hQ.blocks C)) (
      fun C hc => (mem_union.mp hc).elim (fun hC => (hP.inside C hC).trans subset_union_left)
        (fun hC => (hQ.inside C hC).trans subset_union_right)) (?_))
    intro C hc D hD hne
    rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hD with hD | hD
    · exact hP.disjoint C hc D hD hne
    · exact blocks C hc D hD
    · exact (blocks D hD C hc).symm
    · exact hQ.disjoint C hc D hD hne
  · have he : unpacked (A ∪ B) (P ∪ Q) = unpacked A P ∪ unpacked B Q := by
      ext v
      simp only [unpacked,mem_sdiff,mem_union]
      have hc : v ∈ covered (P ∪ Q) ↔ v ∈ covered P ∨ v ∈ covered Q := by
        simp only [mem_covered,mem_union]
        constructor
        · rintro ⟨C,hC | hC,hv⟩
          · exact Or.inl ⟨C,hC,hv⟩
          · exact Or.inr ⟨C,hC,hv⟩
        · rintro (⟨C,hC,hv⟩ | ⟨C,hC,hv⟩)
          · exact ⟨C,Or.inl hC,hv⟩
          · exact ⟨C,Or.inr hC,hv⟩
      rw [hc]
      have h₁ (hv : v ∈ A) (hv' : v ∈ covered Q) : False :=
        disjoint_left.mp hd hv (hQ.covered_subset hv')
      have h₂ (hv : v ∈ B) (hv' : v ∈ covered P) : False :=
        disjoint_left.mp hd (hP.covered_subset hv') hv
      tauto
    unfold packValue
    rw [he,edgeCount_union_of_anticomplete
      (hd.mono (show unpacked A P ⊆ A from sdiff_subset) (show unpacked B Q ⊆ B from sdiff_subset))
      (ha.mono sdiff_subset sdiff_subset),card_union_of_disjoint hdPQ]
    omega

private lemma red_sep {A B : Finset V} (hd : Disjoint A B) (ha : Anticomplete G A B) :
    red G (A ∪ B) = red G A ∪ red G B := by
  have haα := alpha_union_of_anticomplete hd ha
  have hp := packing_sep hd ha (red_packing (G := G) A) (red_packing (G := G) B)
  have hEq : packValue G (A ∪ B) (red G A ∪ red G B) = alpha G (A ∪ B) :=
    hp.2.trans (by rw [red_maximizes,red_maximizes,haα])
  have hSub := (feasible_of_maximizing hp.1 hEq).subset_red
  let R := red G (A ∪ B)
  let P := R.filter fun C => C ⊆ A
  let Q := R.filter fun C => C ⊆ B
  have hR := red_packing (G := G) (A ∪ B)
  have hRP : Packing G A P := (BK.Packing.mk ((hR.sub (filter_subset _ _)).blocks) (
    fun _ hC => (mem_filter.mp hC).2) ((hR.sub (filter_subset _ _)).disjoint))
  have hRQ : Packing G B Q := (BK.Packing.mk ((hR.sub (filter_subset _ _)).blocks) (
    fun _ hC => (mem_filter.mp hC).2) ((hR.sub (filter_subset _ _)).disjoint))
  have hSplit : R = P ∪ Q := by
    apply Subset.antisymm _ (union_subset (filter_subset _ _) (filter_subset _ _))
    intro C hC
    by_cases hCA : C ⊆ A
    · exact mem_union_left _ (mem_filter.mpr ⟨hC,hCA⟩)
    · obtain ⟨v,hv,hvN⟩ := not_subset.mp hCA
      have hvB := (mem_union.mp (hR.inside C hC hv)).resolve_left hvN
      apply mem_union_right _
      refine mem_filter.mpr ⟨hC,fun u hu => (mem_union.mp (hR.inside C hC hu)).resolve_left ?_⟩
      intro huA
      exact ha u huA v hvB ((hR.blocks C hC).1 u hu v hv
        (fun h => disjoint_left.mp hd huA (h.symm ▸ hvB)))
  have he : packValue G A P + packValue G B Q = alpha G A + alpha G B := by
    rw [← (packing_sep hd ha hRP hRQ).2, ← hSplit, red_maximizes, haα]
  have hA := packValue_le_alpha hRP
  have hB := packValue_le_alpha hRQ
  have hmA : packValue G A P = alpha G A := by omega
  have hmB : packValue G B Q = alpha G B := by omega
  apply Subset.antisymm _ hSub
  change R ⊆ _
  rw [hSplit]
  exact union_subset_union (feasible_of_maximizing hRP hmA).subset_red
    (feasible_of_maximizing hRQ hmB).subset_red

private lemma O5Copy.mapEdges {S : Finset V} (h : O5Copy G S) (X : Finset (Fin 9)) :
    inducedEdges G (X.map (BK.O5Copy.vertices h)) = (inducedEdges o5Graph X).map (BK.O5Copy.vertices h).sym2Map := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    constructor
    · intro he
      obtain ⟨ha,hu,hv⟩ := mem_inducedEdges.mp he
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨s(i,j),mem_inducedEdges.mpr ⟨((BK.O5Copy.adj h) _ _).mp ha,hi,hj⟩,rfl⟩
    · intro he
      obtain ⟨e,he,heq⟩ := mem_map.mp he
      rw [← heq]
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨ha,hi,hj⟩ := mem_inducedEdges.mp he
        exact mem_inducedEdges.mpr ⟨((BK.O5Copy.adj h) _ _).mpr ha,mem_map.mpr ⟨i,hi,rfl⟩,
          mem_map.mpr ⟨j,hj,rfl⟩⟩

private lemma O5Copy.mapPackValue {S : Finset V} (h : O5Copy G S)
    (Y : Finset (Fin 9)) (P : Finset (Finset (Fin 9))) :
    packValue G (Y.map (BK.O5Copy.vertices h)) (P.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) =
      packValue o5Graph Y P := by
  have hCov : covered (P.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) = (covered P).map (BK.O5Copy.vertices h) := by
    ext v
    simp only [mem_covered,mem_map]
    constructor
    · rintro ⟨B,⟨C,hC,rfl⟩,hB⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hB
      exact ⟨i,⟨C,hC,hi⟩,rfl⟩
    · rintro ⟨i,⟨C,hC,hi⟩,rfl⟩
      exact ⟨C.map (BK.O5Copy.vertices h),⟨C,hC,rfl⟩,mem_map.mpr ⟨i,hi,rfl⟩⟩
  simp only [packValue,unpacked,hCov,← Finset.map_sdiff,edgeCount,h.mapEdges,card_map]

def o5LeftRemnant (i : Fin 9) : Finset (Fin 9) := ({0,1,2,3,4} : Finset (Fin 9)).erase i

def o5RightRemnant : Finset (Fin 9) := {5,6,7,8}

private lemma remnantCheck :
    ∀ i : Fin 9, i.val < 2 →
      o5LeftRemnant i ∪ o5RightRemnant = univ.erase i ∧
      Disjoint (o5LeftRemnant i) o5RightRemnant ∧
      Pack o5Graph (o5LeftRemnant i) ∧ Pack o5Graph o5RightRemnant ∧
      packValue o5Graph (univ.erase i) ∅ ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} ∧
      packValue o5Graph (univ.erase i) {o5LeftRemnant i} ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} ∧
      packValue o5Graph (univ.erase i) {o5RightRemnant} ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} := by
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by
    have h01 : i.val = 0 ∨ i.val = 1 := by omega
    exact h01.imp Fin.ext Fin.ext
  rcases hi' with rfl | rfl
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | (apply Finset.ext; decide +kernel)
    | (apply disjoint_left.mpr; decide +kernel)
    | (unfold Pack Clq; decide +kernel)
    | decide +kernel

set_option maxHeartbeats 1600000 in
private lemma O5Copy.red_erase {S : Finset V} (h : O5Copy G S) (i : Fin 9) (hi : i.val < 2) :
    red G (S.erase ((BK.O5Copy.vertices h) i)) =
      {(o5LeftRemnant i).map (BK.O5Copy.vertices h),o5RightRemnant.map (BK.O5Copy.vertices h)} := by
  obtain ⟨hr,hd,hPL,hPR,h0,h1,h2⟩ := remnantCheck i hi
  let L := (o5LeftRemnant i).map (BK.O5Copy.vertices h)
  let R := o5RightRemnant.map (BK.O5Copy.vertices h)
  let W := S.erase ((BK.O5Copy.vertices h) i)
  let P := ({L,R} : Finset (Finset V))
  have hW : W = (univ.erase i).map (BK.O5Copy.vertices h) := by
    unfold W
    exact (congrArg (fun X : Finset V => X.erase ((BK.O5Copy.vertices h) i)) (BK.O5Copy.vertexSet h)).symm.trans
      (map_erase _ _ _).symm
  have hUnion : L ∪ R = W := by rw [hW,← hr,map_union]
  have hDisj : Disjoint L R := (disjoint_map _).mpr hd
  have mapPack (U : Finset (Fin 9)) (hU : Pack o5Graph U) : Pack G (U.map (BK.O5Copy.vertices h)) := by
    refine ⟨?_, by rw [card_map,hU.2]⟩
    intro u hu v hv hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact ((BK.O5Copy.adj h) a b).mpr (hU.1 _ ha _ hb (fun he => hne (congrArg (BK.O5Copy.vertices h) he)))
  have pl := mapPack (o5LeftRemnant i) hPL
  have pr := mapPack o5RightRemnant hPR
  have pack : Packing G W P := by
    refine Packing.mk ?_ ?_ ?_
    · intro C hc
      rcases mem_insert.mp hc with rfl | hc
      · exact pl
      · rwa [mem_singleton.mp hc]
    · intro C hc
      rw [← hUnion]
      rcases mem_insert.mp hc with rfl | hc
      · exact subset_union_left
      · rw [mem_singleton.mp hc]; exact subset_union_right
    · intro C hc D hD hne
      simp only [P,mem_insert,mem_singleton] at hc hD
      rcases hc with rfl | rfl <;> rcases hD with rfl | rfl
      · exact (hne rfl).elim
      · exact hDisj
      · exact hDisj.symm
      · exact (hne rfl).elim
  have pv (T : Finset (Finset (Fin 9))) :
      packValue G W (T.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) =
        packValue o5Graph (univ.erase i) T := hW.symm ▸ h.mapPackValue (univ.erase i) T
  have hpv : packValue G W P =
      packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} := by
    simpa [map_insert,map_singleton,P,L,R] using pv {o5LeftRemnant i,o5RightRemnant}
  have feasible : Feasible G W P := by
    refine ⟨pack,?_⟩
    intro T hTP
    by_cases hl : L ∈ T <;> by_cases hr : R ∈ T
    · have he : T = P := Subset.antisymm hTP (by simp [P,insert_subset_iff,hl,hr])
      rw [he]
    · have he : T = {L} := by
        ext C
        have hsub := hTP (x := C)
        simp only [P,mem_insert,mem_singleton] at hsub ⊢
        aesop
      rw [he,hpv]
      simpa [L] using (pv {o5LeftRemnant i}).le.trans h1
    · have he : T = {R} := by
        ext C
        have hsub := hTP (x := C)
        simp only [P,mem_insert,mem_singleton] at hsub ⊢
        aesop
      rw [he,hpv]
      simpa [R] using (pv {o5RightRemnant}).le.trans h2
    · have he : T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro C hc
        rcases mem_insert.mp (hTP hc) with rfl | he
        · exact hl hc
        · exact hr (mem_singleton.mp he ▸ hc)
      rw [he,hpv]
      simpa using (pv ∅).le.trans h0
  have hSub := feasible.subset_red
  apply Subset.antisymm _ hSub
  intro C hC
  by_contra hNC
  have hRed := red_packing (G := G) W
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [(hRed.blocks C hC).2]; decide : 0 < C.card)
  have hvW := hRed.inside C hC hv
  rw [← hUnion] at hvW
  rcases mem_union.mp hvW with hvL | hvR
  · exact disjoint_left.mp (hRed.disjoint _ hC _ (hSub (mem_insert_self _ _))
      (fun e => hNC (e.symm ▸ mem_insert_self _ _))) hv hvL
  · have hm : R ∈ P := mem_insert_of_mem (mem_singleton_self _)
    exact disjoint_left.mp (hRed.disjoint _ hC _ (hSub hm)
      (fun e => hNC (e.symm ▸ hm))) hv hvR

lemma l66_of_isolated {Y S : Finset V} (h : IsolatedO5 G Y S)
    (e : O5Copy G S) (i : Fin 9) (hi : i.val < 2) :
    red G (Y.erase ((BK.O5Copy.vertices e) i)) =
      red G Y ∪ {(o5LeftRemnant i).map (BK.O5Copy.vertices e),o5RightRemnant.map (BK.O5Copy.vertices e)} := by
  have hx := h.1 (e.mem i)
  rw [l66_preserve hx]
  let W := ordinary G Y
  let R := W \ S
  let D := S.erase ((BK.O5Copy.vertices e) i)
  have dR : Disjoint D R := disjoint_left.mpr (fun _ hd hr => (mem_sdiff.mp hr).2 (mem_of_mem_erase hd))
  have hanti : Anticomplete G S R := h.2.2
  have he : W.erase ((BK.O5Copy.vertices e) i) = D ∪ R := by
    ext v
    simp only [D,R,mem_erase,mem_union,mem_sdiff]
    have hv : v ∈ S → v ∈ W := fun hv => h.1 hv
    have hv' : v = (BK.O5Copy.vertices e) i → v ∈ S := fun hh => hh.symm ▸ e.mem i
    tauto
  have noRed : red G R = ∅ := by
    by_contra hn
    have nonempty := nonempty_iff_ne_empty.mpr hn
    have pack := (red_packing (G := G) R).mono_set (show R ⊆ W from sdiff_subset)
    have hlt := ordinary_strict pack nonempty
    have hc : Disjoint S R := disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv').2 hv
    have hEmpty : Packing G S ∅ := by
      refine (BK.Packing.mk (?_) (?_) (?_)) <;> simp
    have hunion : S ∪ R = W := by
      ext v
      simp only [R,mem_union,mem_sdiff]
      have hh : v ∈ S → v ∈ W := fun hv => h.1 hv
      tauto
    have hv := (packing_sep hc hanti hEmpty (red_packing (G := G) R)).2
    have hedges := edgeCount_union_of_anticomplete hc hanti
    rw [hunion,empty_union,red_maximizes] at hv
    rw [hunion] at hedges
    have hf : packValue G S ∅ = edgeCount G S := by simp [packValue,unpacked,covered]
    rw [hf] at hv
    have ha := packValue_le_alpha (G := G) (P := ∅) (Y := R) (by
      refine (BK.Packing.mk (?_) (?_) (?_)) <;> simp)
    have hr : packValue G R ∅ = edgeCount G R := by simp [packValue,unpacked,covered]
    rw [hr] at ha
    change packValue G W (red G R) < edgeCount G W at hlt
    omega
  rw [he,red_sep dR (hanti.mono (erase_subset _ _) Subset.rfl),noRed,union_empty,e.red_erase i hi]

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The no-new-copy conclusion of Lemma 6.6 when the red packs are unchanged. -/
lemma l66_no_new_when_unchanged (hG : Host G) {s : State G} (hs : s.Primary)
    {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v)
    (hRed : red G (s.left.erase x) = red G s.left)
    {C : Finset V} (hC : IsolatedO5 G (s.left.erase x) C) :
    IsolatedO5 G s.left C := by
  classical
  let W := ordinary G s.left
  have hW : ordinary G (s.left.erase x) = W.erase x := by
    ext v
    simp only [ordinary,unpacked,hRed,W,mem_sdiff,mem_erase]
    tauto
  obtain ⟨hCsub,⟨e⟩,hanti⟩ := hC
  rw [hW] at hCsub hanti
  refine ⟨hCsub.trans (erase_subset _ _),⟨e⟩,?_⟩
  intro v hv w hw hvw
  obtain ⟨hwW,hwC⟩ := mem_sdiff.mp hw
  by_cases hwx : w = x
  swap
  · exact hanti v hv w (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwx,hwW⟩,hwC⟩) hvw
  subst w
  have hxC : x ∉ C := fun he => notMem_erase x W (hCsub he)
  have hSO := hJ.subset_ordinary hJG hS
  have props (a : V) (ha : a ∈ S) := s.critical_degrees hG hs hJ hJG hS ha
  obtain ⟨hrx,hcontacts⟩ := (props x hx).2.2.2.2.1 h5
  have hvN : v ∈ nb J S x := hcontacts.symm ▸
    mem_nb.mpr ⟨(hCsub.trans (erase_subset _ _)).trans sdiff_subset hv,hvw.symm⟩
  have hV : v ∈ S.erase x := mem_erase.mpr ⟨hvw.ne,(mem_nb.mp hvN).1⟩
  have hSS : S.erase x ⊆ C := by
    by_contra hn
    let A := S.erase x ∩ C
    have ha : A ⊆ S.erase x := inter_subset_left
    have haNe : A.Nonempty := ⟨v,mem_inter.mpr ⟨hV,hv⟩⟩
    have haP : A ≠ S.erase x := by
      intro hEq
      exact hn (hEq ▸ (inter_subset_right : A ⊆ C))
    apply (hJ.connected_erase hx).2 A ha haNe haP
    intro a ha' b hb hab
    obtain ⟨hbS,hbA⟩ := mem_sdiff.mp hb
    have hb' : b ∈ W.erase x \ C := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨(mem_erase.mp hbS).1,hSO (mem_of_mem_erase hbS)⟩,
        fun hit => hbA (mem_inter.mpr ⟨hbS,hit⟩)⟩
    exact hanti a (mem_inter.mp ha').2 b hb' (hJG hab)
  have hN : ∀ a ∈ nb J S x, a ∈ C ∧ s.ReleasableLeft a := by
    intro a ha
    obtain ⟨haS,hxa⟩ := mem_nb.mp ha
    have haC := hSS (mem_erase.mpr ⟨hxa.ne.symm,haS⟩)
    obtain ⟨i,rfl⟩ := e.exists_vertex haC
    have hg4 : 4 ≤ (nb G C ((BK.O5Copy.vertices e) i)).card := by
      rw [e.degree i]
      split <;> decide
    have hxNB : x ∉ nb G C ((BK.O5Copy.vertices e) i) := fun he => hxC (mem_nb.mp he).1
    have hsub : insert x (nb G C ((BK.O5Copy.vertices e) i)) ⊆ nb G W ((BK.O5Copy.vertices e) i) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_nb.mpr ⟨hSO hx,(hJG hxa).symm⟩
      · exact mem_nb.mpr ⟨mem_of_mem_erase (hCsub (mem_nb.mp hu).1),(mem_nb.mp hu).2⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hxNB] at hc
    change _ ≤ (nb G (ordinary G s.left) ((BK.O5Copy.vertices e) i)).card at hc
    have hmax := (props _ haS).2.1.2
    exact ⟨haC,(props _ haS).2.2.1 (by omega)⟩
  have hc := (State.l311 hG hs hJ hJG hS hx hrx).1
  have hfilter : nb J S x ⊆ s.left.filter
      (fun a => s.ReleasableLeft a ∧ nb G s.right a = nb G s.right x) := by
    intro a ha
    have haS := (mem_nb.mp ha).1
    have haL := hS haS
    have hr := (hN a ha).2
    exact mem_filter.mpr ⟨haL,hr,
      (hShare _ _ (hS hx) haL hrx hr (hJG (mem_nb.mp ha).2)).symm⟩
  exact s.freeLeft (nb J S x) (fun _ ha => hS (mem_nb.mp ha).1) ⟨hc.sub hfilter,h5⟩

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

lemma selectedCrossBound {W : Finset V} {P T : Finset (Finset V)}
    (hP : Feasible G W P) (hT : T ⊆ P) :
    (packingCrossEdges G (unpacked W (P \ T)) T).card ≤ T.card := by
  have he : P \ (P \ T) = T := by
    ext B
    simp only [mem_sdiff]
    exact ⟨by tauto,fun h => ⟨hT h,fun hn => hn.2 h⟩⟩
  have hR := hP.1.residual (show P \ T ⊆ P from sdiff_subset)
  rw [he] at hR
  have hval := hP.2 (P \ T) sdiff_subset
  have hsplit := packing_value_balance hR
  have hE : unpacked (unpacked W (P \ T)) T = unpacked W P := by
    ext v
    have hcovered : v ∈ covered P ↔ v ∈ covered (P \ T) ∨ v ∈ covered T := by
      simp only [mem_covered,mem_sdiff]
      constructor
      · rintro ⟨A,hA,hv⟩
        by_cases hAT : A ∈ T
        · exact Or.inr ⟨A,hAT,hv⟩
        · exact Or.inl ⟨A,⟨hA,hAT⟩,hv⟩
      · rintro (⟨A,hA,hv⟩ | ⟨A,hA,hv⟩)
        · exact ⟨A,hA.1,hv⟩
        · exact ⟨A,hT hA,hv⟩
    simp only [unpacked,mem_sdiff,hcovered]
    tauto
  have hcard := card_sdiff_add_card_eq_card hT
  unfold packValue at hval hsplit
  rw [hE] at hsplit
  omega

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

private lemma crossMem_iff {W : Finset V} {P : Finset (Finset V)} (hP : Packing G W P)
    {u v : V} :
    s(u,v) ∈ packingCrossEdges G W P ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W ∧
      ∃ A ∈ P, (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
  constructor
  · intro he
    obtain ⟨hEdge,hOut⟩ := mem_sdiff.mp he
    obtain ⟨hAdj,hu,hv⟩ := mem_inducedEdges.mp hEdge
    refine ⟨hAdj,hu,hv,?_⟩
    have hcovered : u ∈ covered P ∨ v ∈ covered P := by
      by_contra hn
      push Not at hn
      exact hOut (mem_union_left _ (mem_inducedEdges.mpr
        ⟨hAdj,mem_sdiff.mpr ⟨hu,hn.1⟩,mem_sdiff.mpr ⟨hv,hn.2⟩⟩))
    rcases hcovered with huP | hvP
    · obtain ⟨A,hA,huA⟩ := mem_covered.mp huP
      exact ⟨A,hA,Or.inl ⟨huA,fun hvA =>
        hOut (mem_union_right _ (mem_biUnion.mpr ⟨A,hA,mem_inducedEdges.mpr ⟨hAdj,huA,hvA⟩⟩))⟩⟩
    · obtain ⟨A,hA,hvA⟩ := mem_covered.mp hvP
      exact ⟨A,hA,Or.inr ⟨hvA,fun huA =>
        hOut (mem_union_right _ (mem_biUnion.mpr ⟨A,hA,mem_inducedEdges.mpr ⟨hAdj,huA,hvA⟩⟩))⟩⟩
  · rintro ⟨hAdj,hu,hv,A,hA,hside⟩
    rcases hside with ⟨huA,hvA⟩ | ⟨hvA,huA⟩
    · exact crossMem hP hA huA hv hvA hAdj
    · rw [Sym2.eq_swap]
      exact crossMem hP hA hvA hu huA hAdj.symm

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

private lemma criticalCutSum {S : Finset V} {P : Finset (Finset V)}
    (hJ : Critical4 J S) (hn : ∀ A ∈ P, (S ∩ A).Nonempty ∧ S ∩ A ≠ S) :
    4 * P.card ≤ ∑ A ∈ P, (cutEdges J S A).card := by
  have hh := sum_le_sum (s := P) (fun A ha =>
    hJ.cut_ge_four inter_subset_left (hn A ha).1 (hn A ha).2)
  rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm] at hh
  refine hh.trans_eq (sum_congr rfl fun A _ => ?_)
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [mem_cutEdges,mem_inter]
    tauto

private lemma sumCutsWithHigh {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    {x : V} (hx : x ∉ covered P) {E : Finset (Sym2 V)}
    (hE : ∀ A ∈ P, cutEdges J S A ⊆ E ∪ (nb J S x).image (Sym2.mk x)) :
    ∑ A ∈ P, (cutEdges J S A).card ≤ 2 * E.card + (nb J S x).card := by
  let X := (nb J S x).image (Sym2.mk x)
  rw [sumCutCard hE, ← sdiff_union_self_eq_union]
  have hd : Disjoint (E \ X) X := disjoint_sdiff.symm
  rw [sum_union hd]
  have h1 := sum_le_sum (s := E \ X) (fun e _ => cutCountUpper (J := J) (S := S) hP e)
  have h2 : (∑ e ∈ X, (P.filter fun A => e ∈ cutEdges J S A).card) ≤
      ∑ _e ∈ X, (1 : Nat) := sum_le_sum (fun e he => by
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    exact cutStarCount (J := J) (S := S) hP hx (b := b))
  simp only [sum_const_nat, Nat.mul_one] at h1 h2
  have h3 := card_le_card (sdiff_subset : E \ X ⊆ E)
  have h4 : X.card ≤ (nb J S x).card := card_image_le
  omega

private lemma criticalDeletionPartition {Y S : Finset V} {x : V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ ordinary G Y)
    (hx : x ∈ S) (h5 : (nb J S x).card = 5) (hSize : 5 < S.card)
    (hNx : nb G (ordinary G Y) x = nb J S x)
    (hNew : (red G ((ordinary G Y).erase x)).Nonempty) :
    let T := (red G ((ordinary G Y).erase x)).filter fun A => (S ∩ A).Nonempty
    T.card = 2 ∧ S.erase x ⊆ covered T := by
  classical
  let W := ordinary G Y
  let Z := W.erase x
  let P := red G Z
  let T := P.filter fun A => (S ∩ A).Nonempty
  let B := S.erase x \ covered T
  let U := unpacked Z (P \ T)
  let E := packingCrossEdges G U T
  change T.card = 2 ∧ S.erase x ⊆ covered T
  have hT : T ⊆ P := filter_subset _ _
  have hp := feasible_of_maximizing (red_packing (G := G) Z) (red_maximizes (G := G) Z)
  have hET := selectedCrossBound hp hT
  have hPT : Packing G U T := by
    have he : P \ (P \ T) = T := by
      ext A
      simp only [mem_sdiff]
      exact ⟨by tauto,fun h => ⟨hT h, fun he => he.2 h⟩⟩
    rw [← he]
    exact hp.1.residual sdiff_subset
  have hSU : S.erase x ⊆ U := by
    intro v hv
    obtain ⟨hvx,hvS⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx,hS hvS⟩,?_⟩
    rintro he
    obtain ⟨A,hA,hvA⟩ := mem_covered.mp he
    exact (mem_sdiff.mp hA).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hA).1,⟨v,mem_inter.mpr ⟨hvS,hvA⟩⟩⟩)
  have hTne : T.Nonempty := by
    by_contra hn
    have hPack := hp.1.mono_set (erase_subset _ _)
    have hgt := ordinary_cross_gt hPack hNew
    have hle : packingCrossEdges G W P ⊆ packingCrossEdges G Z P := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,hu,hv,A,hA,hside⟩ := (crossMem_iff hPack).mp he
        have hh {a b : V} (ha : a ∈ A) (hb : b ∈ W) (hab : G.Adj a b) :
            b ≠ x := by
          intro eq
          have hnS := (mem_nb.mp (hNx ▸ mem_nb.mpr
            ⟨hPack.inside _ hA ha,(eq ▸ hab).symm⟩)).1
          exact hn ⟨A,mem_filter.mpr ⟨hA,⟨a,mem_inter.mpr ⟨hnS,ha⟩⟩⟩⟩
        apply (crossMem_iff hp.1).mpr
        refine ⟨hAdj,?_,?_,A,hA,hside⟩
        · exact hside.elim (fun h => hp.1.inside _ hA h.1)
            (fun h => mem_erase.mpr ⟨hh h.1 hu hAdj.symm,hu⟩)
        · exact hside.elim (fun h => mem_erase.mpr ⟨hh h.1 hv hAdj,hv⟩)
            (fun h => hp.1.inside _ hA h.1)
    have hPbound := packing_value_balance hp.1
    have hPmax := red_maximizes (G := G) Z
    have hbase := edgeCount_le_alpha (G := G) Z
    have hc := card_le_card hle
    change P.card < (packingCrossEdges G W P).card at hgt
    change packValue G Z P + (packingCrossEdges G Z P).card = edgeCount G Z + P.card at hPbound
    change packValue G Z P = alpha G Z at hPmax
    omega
  have hcutBase (A : Finset V) (ha : A ∈ T ∨ A = B) :
      cutEdges J S A ⊆ E ∪ (nb J S x).image (Sym2.mk x) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
      by_cases hux : u = x
      · subst u
        exact mem_union_right _ (mem_image.mpr ⟨v,mem_nb.mpr ⟨hv,hAdj⟩,rfl⟩)
      by_cases hvx : v = x
      · subst v
        exact mem_union_right _ (mem_image.mpr ⟨u,mem_nb.mpr ⟨hu,hAdj.symm⟩,Sym2.eq_swap⟩)
      have huS : u ∈ S.erase x := mem_erase.mpr ⟨hux,hu⟩
      have hvS : v ∈ S.erase x := mem_erase.mpr ⟨hvx,hv⟩
      apply mem_union_left
      rcases ha with ha | rfl
      · exact (crossMem_iff hPT).mpr ⟨hJG hAdj,hSU huS,hSU hvS,A,ha,hSep⟩
      · apply (crossMem_iff hPT).mpr
        refine ⟨hJG hAdj,hSU huS,hSU hvS,?_⟩
        rcases hSep with ⟨huB,hvB⟩ | ⟨hvB,huB⟩
        · obtain ⟨C,hC,hvC⟩ := mem_covered.mp
            (show v ∈ covered T from by by_contra hn; exact hvB (mem_sdiff.mpr ⟨hvS,hn⟩))
          exact ⟨C,hC,Or.inr ⟨hvC,fun huC =>
            (mem_sdiff.mp huB).2 (mem_covered.mpr ⟨C,hC,huC⟩)⟩⟩
        · obtain ⟨C,hC,huC⟩ := mem_covered.mp
            (show u ∈ covered T from by by_contra hn; exact huB (mem_sdiff.mpr ⟨huS,hn⟩))
          exact ⟨C,hC,Or.inl ⟨huC,fun hvC =>
            (mem_sdiff.mp hvB).2 (mem_covered.mpr ⟨C,hC,hvC⟩)⟩⟩
  have hTB (A : Finset V) (ha : A ∈ T) : Disjoint A B :=
    disjoint_left.mpr fun v hv hvB => (mem_sdiff.mp hvB).2 (mem_covered.mpr ⟨A,ha,hv⟩)
  have hxT : x ∉ covered T := fun he => by
    obtain ⟨A,hA,ha⟩ := mem_covered.mp he
    exact notMem_erase x W (hp.1.inside _ (hT hA) ha)
  have hSmall (A : Finset V) (ha : A ∈ T) : (S ∩ A).Nonempty ∧ S ∩ A ≠ S := by
    refine ⟨(mem_filter.mp ha).2,fun he => ?_⟩
    exact hxT (mem_covered.mpr ⟨A,ha,(mem_inter.mp (he.symm ▸ hx)).2⟩)
  have hBempty : B = ∅ := by
    by_contra hB
    obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr hB
    have hnBT : B ∉ T := fun he => disjoint_left.mp (hTB B he) hb hb
    let D := insert B T
    have hD : ∀ A ∈ D, ∀ C ∈ D, A ≠ C → Disjoint A C := by
      intro A ha C hc hne
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc
      · exact (hne rfl).elim
      · exact (hTB C hc).symm
      · exact hTB A ha
      · exact hPT.disjoint _ ha _ hc hne
    have hxD : x ∉ covered D := fun he => by
      obtain ⟨A,hA,hxA⟩ := mem_covered.mp he
      rcases mem_insert.mp hA with rfl | hA
      · exact notMem_erase _ _ (mem_sdiff.mp hxA).1
      · exact hxT (mem_covered.mpr ⟨A,hA,hxA⟩)
    have hlo := criticalCutSum hJ (P := D) (by
      intro A ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨⟨b,mem_inter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hb).1,hb⟩⟩,
          fun eq => notMem_erase _ _ (mem_sdiff.mp (mem_inter.mp (eq.symm ▸ hx)).2).1⟩
      · exact hSmall A ha)
    have hhi := sumCutsWithHigh hD hxD (fun A ha =>
      hcutBase A ((mem_insert.mp ha).symm))
    change _ ≤ 2 * E.card + _ at hhi
    rw [h5] at hhi
    change 4 * (insert B T).card ≤ _ at hlo
    rw [card_insert_of_notMem hnBT] at hlo
    have hpos := card_pos.mpr hTne
    change E.card ≤ T.card at hET
    omega
  have hC : S.erase x ⊆ covered T := sdiff_eq_empty_iff_subset.mp hBempty
  have hlo := criticalCutSum hJ hSmall
  have hhi := sumCutsWithHigh hPT.disjoint hxT (fun A hA => hcutBase A (.inl hA))
  change _ ≤ 2 * E.card + _ at hhi
  rw [h5] at hhi
  change E.card ≤ T.card at hET
  have h2 : T.card ≤ 2 := by omega
  have hgt : 1 < T.card := by
    by_contra hh
    obtain ⟨A,hA⟩ := hTne
    have he : T = {A} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hA)
      (by rw [card_singleton]; omega) |>.symm
    rw [he] at hC
    have hCA : covered ({A} : Finset (Finset V)) = A := by simp [covered]
    rw [hCA] at hC
    have hc := card_le_card hC
    rw [card_erase_of_mem hx,(hPT.blocks _ hA).2] at hc
    omega
  exact ⟨by omega,hC⟩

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

private lemma inducedDegree (S : Finset V) (v : (S : Set V)) :
    (J.induce (S : Set V)).degree v = (nb J S v).card := by
  let f : (S : Set V) ↪ V := Function.Embedding.subtype _
  have he : ((J.induce (S : Set V)).neighborFinset v).map f = nb J S v := by
    ext w
    simp [f,mem_nb,and_comm]
  rw [← he,card_map]
  rfl

private lemma inducedEdgeCount (S : Finset V) :
    edgeCount J S = (J.induce (S : Set V)).edgeFinset.card := by
  have h := J.map_edgeFinset_induce (s := (S : Set V))
  have hc := congrArg Finset.card h
  rw [card_map] at hc
  rw [edgeCount,inducedEdges]
  have hCount (f g : Fintype (J.induce (S : Set V)).edgeSet) :
      (@SimpleGraph.edgeFinset _ (J.induce (S : Set V)) f).card =
        (@SimpleGraph.edgeFinset _ (J.induce (S : Set V)) g).card :=
    congrArg (fun e => (@SimpleGraph.edgeFinset _ (J.induce (S : Set V)) e).card)
      (Subsingleton.elim f g)
  simp only [Finset.toFinset_coe] at hc
  exact hc.symm.trans (hCount _ _)

private lemma o5_of_catalog
    (catalog : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
    (∀ P : (W : Type) → SimpleGraph W → Prop, (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) → (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) → (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) → (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') → (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) → P W K ) →
    (∀ v, K.degree v ≤ 5) →
    (∀ a b c, K.degree a = 5 → K.degree b = 5 → K.degree c = 5 →
      a ≠ c → K.Adj a b → K.Adj b c → K.Adj a c) →
    ∃ rows ∈ ([#[30,29,27,23,15],
      #[124,412,27,23,15,449,417,354,226],
      #[1140,6256,1921,7040,99,83,51,780,652,396,6149,5130,3082],
      #[1140,6256,2945,6016,99,83,51,780,652,396,6153,5126,3082],
      #[2164,4216,6529,7682,99,83,51,1796,1668,1416,904,4109,2062],
      #[33220,66016,69121,36368,94216,61442,387,323,195,3084,2572,1548,24624,20528,12336,65577,32790],
      #[33220,66016,36353,69136,94216,61442,387,323,195,3084,2572,1548,24624,20528,12336,65573,32794],
      #[468,98752,3601,101888,28677,126976,387,323,195,3084,2572,1548,24624,20528,12336,65578,32810]] : List (Array Nat)),
      ∃ e : W ≃ Fin rows.size,
        ∀ a b, K.Adj a b ↔ ((rows[(e a).val]?).getD 0).testBit (e b).val = true)
    {W : Type} [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : FiveOre K) (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K) (hCard : Fintype.card W = 9) : Nonempty (K ≃g o5Graph) := by
  have hOre := hK
  simp only [FiveOre, OreComposition, and_imp] at hOre
  obtain ⟨rows, hRows, e, adj⟩ := catalog W K hOre hMax hHigh
  have hSize : rows.size = 9 := by simpa using (Fintype.card_congr e).symm.trans hCard
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hRows
  rcases hRows with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((show ¬ (5 : Nat) = 9 by decide) hSize)
  · exact ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩
  · exact False.elim ((show ¬ (13 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (13 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (13 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (17 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (17 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (17 : Nat) = 9 by decide) hSize)

lemma critical_nine_is_o5 (h1 : DensityH1) (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (h9 : S.card = 9) (h19 : edgeCount J S ≤ 19)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v) : Nonempty (O5Copy J S) := by
  classical
  let K := J.induce (S : Set V)
  have hK9 : Fintype.card (S : Set V) = 9 := (Fintype.card_coe S).trans h9
  have hK19 : K.edgeSet.ncard ≤ 19 := by
    rw [← K.coe_edgeFinset,Set.ncard_coe_finset,← inducedEdgeCount]
    exact h19
  obtain ⟨hc,hm⟩ := criticalInduce hJ
  have hOre : FiveOre K := by
    by_contra hn
    have hh := h1 _ K hc hm hn
    omega
  have hD (v : (S : Set V)) : K.degree v ≤ 5 := by
    rw [inducedDegree]
    exact (s.critical_degrees hG hs hJ hJG hS v.property).2.2.2.1
  have hHigh : HighComponents K := by
    intro a b c ha hb hc hac hab hbc
    have a5 := (inducedDegree (J := J) S a).symm.trans ha
    have b5 := (inducedDegree (J := J) S b).symm.trans hb
    have c5 := (inducedDegree (J := J) S c).symm.trans hc
    obtain ⟨ar,an⟩ := (s.critical_degrees hG hs hJ hJG hS a.property).2.2.2.2.1 a5
    obtain ⟨br,_⟩ := (s.critical_degrees hG hs hJ hJG hS b.property).2.2.2.2.1 b5
    obtain ⟨cr,_⟩ := (s.critical_degrees hG hs hJ hJG hS c.property).2.2.2.2.1 c5
    have hab' : J.Adj a.val b.val := hab
    have hbc' : J.Adj b.val c.val := hbc
    have e1 := hShare _ _ (hS a.property) (hS b.property) ar br (hJG hab')
    have e2 := hShare _ _ (hS b.property) (hS c.property) br cr (hJG hbc')
    have cl := (State.l311 hG hs hJ hJG hS a.property ar).1
    have hg := cl _ (mem_filter.mpr ⟨hS a.property,ar,rfl⟩)
      _ (mem_filter.mpr ⟨hS c.property,cr,(e1.trans e2).symm⟩)
      (fun he => hac (Subtype.ext he))
    change J.Adj a.val c.val
    exact (mem_nb.mp (an.symm ▸ mem_nb.mpr ⟨hS c.property,hg⟩)).2
  obtain ⟨classify⟩ := (inferInstance : HasOreCatalog)
  obtain ⟨e⟩ := o5_of_catalog classify hOre hD hHigh hK9
  let f := e.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨BK.O5Copy.mk f ?_ (fun i j => e.symm.map_rel_iff)⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact (e.symm i).property
  · intro hv
    exact mem_map.mpr ⟨e ⟨v,hv⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)⟩

private lemma contactsCut {S A : Finset V} (hA : A ⊆ S) :
    (cutEdges J S A).card = contacts J A (S \ A) := by
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hA
  rw [← contact_edges_card (G := J) (disjoint_sdiff : Disjoint A (S \ A)),he]

private lemma crossingSymm {A B : Finset V} (hd : Disjoint A B) :
    cutEdges J (A ∪ B) A = cutEdges J (B ∪ A) B := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hu := fun a b => disjoint_left.mp hd (a : u ∈ A) (b : u ∈ B)
    have hv := fun a b => disjoint_left.mp hd (a : v ∈ A) (b : v ∈ B)
    simp only [mem_cutEdges,mem_union]
    tauto

private lemma cutContactLower {S A : Finset V} (hJ : Critical4 J S) (hA : A ⊆ S) :
    A.card * (5 - A.card) ≤ (cutEdges J S A).card := by
  rw [contactsCut hA,contacts]
  calc
    _ = ∑ _v ∈ A, (5 - A.card) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      have hd := hJ.min_degree (hA hv)
      rw [nb_split A S hA] at hd
      have hsub : nb J A v ⊆ A.erase v := fun _ hu =>
        mem_erase.mpr ⟨(mem_nb.mp hu).2.ne.symm,(mem_nb.mp hu).1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hv] at hc
      have hp := card_pos.mpr ⟨v,hv⟩
      omega

private lemma criticalPartFull {S A : Finset V} {x : V}
    (hJ : Critical4 J S) (hA : A ⊆ S) (hne : A.Nonempty) (hle : A.card ≤ 4)
    (hNx : (cutEdges J S A).card ≤ A.card + 2) :
    A.card = 4 := by
  have hh := cutContactLower hJ hA
  have hn := card_pos.mpr hne
  interval_cases h : A.card <;> omega

set_option maxHeartbeats 1000000 in
private lemma criticalTwoPacks {W S : Finset V} {x : V} {A B : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hSW : S.erase x ⊆ W) (hxW : x ∉ W) (hx : x ∈ S)
    (h5 : (nb J S x).card = 5)
    (hp : Packing G W {A,B}) (hAB : A ≠ B)
    (ha : (S ∩ A).Nonempty) (hb : (S ∩ B).Nonempty)
    (hcov : S.erase x ⊆ A ∪ B)
    (hE : (packingCrossEdges G W {A,B}).card ≤ 2) :
    S.erase x = A ∪ B ∧ S.card = 9 ∧ edgeCount J S ≤ 19 ∧
      (cutEdges J (A ∪ B) A).card = 2 := by
  let A' := S ∩ A
  let B' := S ∩ B
  have hAp : A ∈ ({A,B} : Finset (Finset V)) := mem_insert_self _ _
  have hBp : B ∈ ({A,B} : Finset (Finset V)) := mem_insert_of_mem (mem_singleton_self _)
  have hA4 := (hp.blocks A hAp).2
  have hB4 := (hp.blocks B hBp).2
  have hAW := hp.inside A hAp
  have hBW := hp.inside B hBp
  have hxA : x ∉ A := fun he => hxW (hAW he)
  have hxB : x ∉ B := fun he => hxW (hBW he)
  have hd := hp.disjoint A hAp B hBp hAB
  have hd' : Disjoint A' B' := hd.mono inter_subset_right inter_subset_right
  have hCov' : A' ∪ B' = S.erase x := by
    ext v
    simp only [A',B',mem_erase,mem_union,mem_inter]
    have hL := fun h => (mem_union.mp (hcov (mem_erase.mpr h)) : v ∈ A ∨ v ∈ B)
    have hLA : v ∈ A → v ≠ x := fun h e => hxA (e ▸ h)
    have hLB : v ∈ B → v ≠ x := fun h e => hxB (e ▸ h)
    tauto
  have cutBound {D : Finset V} (hDP : D ∈ ({A,B} : Finset (Finset V))) :
      (cutEdges J S (S ∩ D)).card ≤ (S ∩ D).card + 2 := by
    let E := packingCrossEdges G W {A,B}
    let X := (nb J (S ∩ D) x).image (Sym2.mk x)
    have hsub : cutEdges J S (S ∩ D) ⊆ E ∪ X := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
        have hxD : x ∉ S ∩ D := fun hxD =>
          hxW (hp.inside D hDP (mem_inter.mp hxD).2)
        by_cases hux : u = x
        · subst u
          exact mem_union_right _ (mem_image.mpr ⟨v,mem_nb.mpr
            ⟨(hSep.resolve_left (fun h => hxD h.1)).1,hAdj⟩,rfl⟩)
        by_cases hvx : v = x
        · subst v
          exact mem_union_right _ (mem_image.mpr ⟨u,mem_nb.mpr
            ⟨(hSep.resolve_right (fun h => hxD h.1)).1,hAdj.symm⟩,Sym2.eq_swap⟩)
        apply mem_union_left
        apply (crossMem_iff hp).mpr
        refine ⟨hJG hAdj,hSW (mem_erase.mpr ⟨hux,hu⟩),hSW (mem_erase.mpr ⟨hvx,hv⟩),D,hDP,?_⟩
        simp only [mem_inter] at hSep
        tauto
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    have hxX : X.card ≤ (S ∩ D).card := card_image_le.trans (card_le_card (nb_sub _ _))
    change E.card ≤ 2 at hE
    omega
  have hA'4 : A'.card = 4 := criticalPartFull (x := x) hJ inter_subset_left ha
    ((card_le_card (inter_subset_right : A' ⊆ A)).trans hA4.le) (cutBound hAp)
  have hB'4 : B'.card = 4 := criticalPartFull (x := x) hJ inter_subset_left hb
    ((card_le_card (inter_subset_right : B' ⊆ B)).trans hB4.le) (cutBound hBp)
  have heA : A' = A := eq_of_subset_of_card_le inter_subset_right (hA4.trans hA'4.symm).le
  have heB : B' = B := eq_of_subset_of_card_le inter_subset_right (hB4.trans hB'4.symm).le
  rw [heA,heB] at hCov'
  have h9 : S.card = 9 := by
    have he := congrArg card hCov'
    rw [card_union_of_disjoint hd,hA4,hB4,card_erase_of_mem hx] at he
    omega
  have hcross : cutEdges J (A ∪ B) A ⊆ packingCrossEdges G W {A,B} := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
      exact (crossMem_iff hp).mpr ⟨hJG hAdj,union_subset hAW hBW hu,
        union_subset hAW hBW hv,A,hAp,hSep⟩
  have hCrossLe := (card_le_card hcross).trans hE
  have hCrossCnt : contacts J A B = (cutEdges J (A ∪ B) A).card :=
    (contact_edges_card hd).symm
  have hCrossCnt' : contacts J B A = (cutEdges J (A ∪ B) A).card :=
    (contact_edges_card hd.symm).symm.trans (congrArg card (crossingSymm hd).symm)
  have edgesLe (D : Finset V) (hDP : D ∈ ({A,B} : Finset (Finset V))) :
      edgeCount J D ≤ 6 := by
    have he := card_le_card (s := inducedEdges J D) (t := inducedEdges G D) (by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,hu,hv⟩ := mem_inducedEdges.mp he
        exact mem_inducedEdges.mpr ⟨hJG hAdj,hu,hv⟩)
    change edgeCount J D ≤ edgeCount G D at he
    rw [edgeCount_clique (hp.blocks D hDP).1,(hp.blocks D hDP).2] at he
    exact he
  have h19 : edgeCount J S ≤ 19 := by
    rw [edgeCount_erase (G := J) S x hx,← hCov',edgeCount_split hd,h5,hCrossCnt]
    have := edgesLe A hAp
    have := edgesLe B hBp
    omega
  have hAS : A ⊆ S := heA ▸ inter_subset_left
  have hBS : B ⊆ S := heB ▸ inter_subset_left
  have hAcut := hJ.cut_ge_four hAS (heA ▸ ha) (fun he => hxA (he.symm ▸ hx))
  have hBcut := hJ.cut_ge_four hBS (heB ▸ hb) (fun he => hxB (he.symm ▸ hx))
  have hSA : S \ A = insert x B := by
    ext v
    have he : v ∈ S.erase x ↔ v ∈ A ∪ B := hCov'.symm ▸ Iff.rfl
    simp only [mem_erase,mem_union] at he
    simp only [mem_sdiff,mem_insert]
    have := fun (hv : v = x) => hv.symm ▸ hx
    have := fun (hv : v = x) => fun (ha : v ∈ A) => hxA (hv ▸ ha)
    have := fun (hb : v ∈ B) => disjoint_left.mp hd.symm hb
    tauto
  have hSB : S \ B = insert x A := by
    ext v
    have he : v ∈ S.erase x ↔ v ∈ A ∪ B := hCov'.symm ▸ Iff.rfl
    simp only [mem_erase,mem_union] at he
    simp only [mem_sdiff,mem_insert]
    have := fun (hv : v = x) => hv.symm ▸ hx
    have := fun (hv : v = x) => fun (hb : v ∈ B) => hxB (hv ▸ hb)
    have := fun (ha : v ∈ A) => disjoint_left.mp hd ha
    tauto
  have contactsHigh {D E : Finset V} (hn : x ∉ E) :
      contacts J D (insert x E) = contacts J D E + (nb J D x).card := by
    unfold contacts
    -- Split the neighbor count at the one extra vertex.
    have eq (v : V) : (nb J (insert x E) v).card =
        (nb J E v).card + if J.Adj x v then 1 else 0 := by
      by_cases he : J.Adj x v
      · have hEq : nb J (insert x E) v = insert x (nb J E v) := by
          ext w
          simp only [mem_nb,mem_insert]
          constructor
          · rintro ⟨rfl | hw,ha⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw,ha⟩
          · rintro (rfl | ⟨hw,ha⟩)
            · exact ⟨Or.inl rfl,he.symm⟩
            · exact ⟨Or.inr hw,ha⟩
        rw [hEq,card_insert_of_notMem (fun hx => hn (mem_nb.mp hx).1),if_pos he]
      · have hEq : nb J (insert x E) v = nb J E v := by
          ext w
          simp only [mem_nb,mem_insert]
          constructor
          · rintro ⟨rfl | hw,ha⟩
            · exact (he ha.symm).elim
            · exact ⟨hw,ha⟩
          · exact fun ⟨hw,ha⟩ => ⟨Or.inr hw,ha⟩
        simp [hEq,he]
    simp_rw [eq]
    rw [sum_add_distrib]
    congr 1
    rw [← sum_filter, sum_const_nat (fun _ _ => rfl),Nat.mul_one]
    rfl
  rw [contactsCut hAS, hSA,contactsHigh hxB,hCrossCnt] at hAcut
  rw [contactsCut hBS, hSB,contactsHigh hxA,hCrossCnt'] at hBcut
  have hdeg : (nb J A x).card + (nb J B x).card = 5 := by
    rw [← card_union_of_disjoint (hd.mono (nb_sub _ _) (nb_sub _ _))]
    have hh : nb J A x ∪ nb J B x = nb J S x := by
      ext v
      simp only [mem_union,mem_nb]
      have hh : v ∈ A ∪ B ↔ v ∈ S.erase x := hCov' ▸ Iff.rfl
      simp only [mem_union,mem_erase] at hh
      exact ⟨fun he => ⟨(hh.mp (he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))).2,
        he.elim And.right And.right⟩,
        fun ⟨hv,hxv⟩ => (hh.mpr ⟨hxv.ne.symm,hv⟩).elim
          (fun ha => Or.inl ⟨ha,hxv⟩) (fun hb => Or.inr ⟨hb,hxv⟩)⟩
    rwa [hh]
  exact ⟨hCov'.symm,h9,h19,by omega⟩

set_option maxHeartbeats 1000000 in
private lemma saturatedRedPair {Y S : Finset V} {x : V} {A B : Finset V}
    (hJG : J ≤ G) (hS : S ⊆ ordinary G Y) (hx : x ∈ S)
    (hNx : nb G (ordinary G Y) x = nb J S x)
    (hCov : S.erase x = A ∪ B) (hAB : A ≠ B)
    (hA : A ∈ red G ((ordinary G Y).erase x))
    (hB : B ∈ red G ((ordinary G Y).erase x))
    (h2 : (cutEdges J (A ∪ B) A).card = 2) :
    red G ((ordinary G Y).erase x) = {A,B} ∧
      Anticomplete G S (ordinary G Y \ S) := by
  let W := ordinary G Y
  let Z := W.erase x
  let P := red G Z
  let E := packingCrossEdges G Z P
  let C := cutEdges J (A ∪ B) A
  let T : Finset (Finset V) := {A,B}
  let O := P \ T
  have hp := red_packing (G := G) Z
  have hTZ : T ⊆ P := by
    intro D hD
    rcases eq_or_of_mem_pair hD with rfl | rfl
    · exact hA
    · exact hB
  have hd := hp.disjoint _ hA _ hB hAB
  have hSub : A ∪ B ⊆ Z := union_subset (hp.inside A hA) (hp.inside B hB)
  have hC : C ⊆ E := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨he,⟨hu,hv⟩,hs⟩ := mem_cutEdges.mp he
      exact (crossMem_iff hp).mpr ⟨hJG he,hSub hu,hSub hv,A,hA,hs⟩
  have hE : E.card ≤ P.card := by
    have hval := packing_value_balance hp
    have hmax := red_maximizes (G := G) Z
    have hle := edgeCount_le_alpha (G := G) Z
    change packValue G Z P + E.card = edgeCount G Z + P.card at hval
    change packValue G Z P = alpha G Z at hmax
    omega
  have hOempty : O = ∅ := by
    by_contra hn
    have hOp := hp.sub (sdiff_subset : O ⊆ P)
    have hOw := hOp.mono_set (erase_subset _ _)
    let K := packingCrossEdges G W O
    have hgt : O.card < K.card := ordinary_cross_gt hOw (nonempty_iff_ne_empty.mpr hn)
    have hOC : Disjoint K C := by
      apply disjoint_left.mpr
      intro e he hc
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨_,_,_,D,hD,hs⟩ := (crossMem_iff hOw).mp he
        obtain ⟨_,⟨hu,hv⟩,_⟩ := mem_cutEdges.mp hc
        have hno (a : V) (ha : a ∈ A ∪ B) (haD : a ∈ D) : False := by
          rcases mem_union.mp ha with ha | ha
          · exact disjoint_left.mp (hp.disjoint _ (mem_sdiff.mp hD).1 _ hA
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_self _ _))) haD ha
          · exact disjoint_left.mp (hp.disjoint _ (mem_sdiff.mp hD).1 _ hB
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))) haD ha
        exact hs.elim (fun h => hno _ hu h.1) (fun h => hno _ hv h.1)
    have hK : K ⊆ E := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,hu,hv,D,hD,hSep⟩ := (crossMem_iff hOw).mp he
        have hD' := (mem_sdiff.mp hD).1
        have hnotX {a b : V} (ha : a ∈ D) (hEdge : G.Adj a b) : b ≠ x := by
          intro heq
          have hna : a ∈ S := (mem_nb.mp (hNx ▸
            mem_nb.mpr ⟨hOw.inside _ hD ha,(heq ▸ hEdge).symm⟩)).1
          have hna' : a ∈ A ∪ B := hCov ▸ mem_erase.mpr
            ⟨(mem_erase.mp (hOp.inside _ hD ha)).1,hna⟩
          rcases mem_union.mp hna' with ha' | ha'
          · exact disjoint_left.mp (hp.disjoint _ hD' _ hA
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_self _ _))) ha ha'
          · exact disjoint_left.mp (hp.disjoint _ hD' _ hB
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))) ha ha'
        refine (crossMem_iff hp).mpr ⟨hAdj,?_,?_,D,hD',hSep⟩
        · exact hSep.elim (fun h => hOp.inside _ hD h.1)
            (fun h => mem_erase.mpr ⟨hnotX h.1 hAdj.symm,hu⟩)
        · exact hSep.elim (fun h => mem_erase.mpr ⟨hnotX h.1 hAdj,hv⟩)
            (fun h => hOp.inside _ hD h.1)
    have htotal := card_le_card (union_subset hK hC)
    rw [card_union_of_disjoint hOC] at htotal
    have hparts := card_sdiff_add_card_eq_card hTZ
    change O.card + T.card = P.card at hparts
    have hTc : T.card = 2 := card_pair hAB
    change C.card = 2 at h2
    omega
  have hP : P = T := Subset.antisymm (sdiff_eq_empty_iff_subset.mp hOempty) hTZ
  have hCE : E = C := by
    apply (eq_of_subset_of_card_le hC _).symm
    rw [hP,show T.card = 2 from card_pair hAB] at hE
    exact hE.trans h2.ge
  refine ⟨hP,?_⟩
  intro u hu v hv huv
  obtain ⟨hvW,hvS⟩ := mem_sdiff.mp hv
  by_cases hux : u = x
  · subst u
    exact hvS (mem_nb.mp (hNx ▸ mem_nb.mpr ⟨hvW,huv⟩)).1
  have hu' : u ∈ A ∪ B := hCov ▸ mem_erase.mpr ⟨hux,hu⟩
  have hv' : v ∉ A ∪ B := fun he => hvS (mem_of_mem_erase (hCov.symm ▸ he))
  have hvZ : v ∈ Z := mem_erase.mpr ⟨fun he => hvS (he.symm ▸ hx),hvW⟩
  have he : s(u,v) ∈ E := by
    rcases mem_union.mp hu' with huA | huB
    · exact crossMem hp hA huA hvZ (fun he => hv' (mem_union_left _ he)) huv
    · exact crossMem hp hB huB hvZ (fun he => hv' (mem_union_right _ he)) huv
  have he' := hCE ▸ he
  exact hv' (mem_cutEdges.mp he').2.1.2

theorem l66_necessity (h1 : DensityH1) (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v)
    (hNew : red G (s.left.erase x) ≠ red G s.left) :
    IsolatedO5 G s.left S := by
  let W := ordinary G s.left
  let Z := W.erase x
  let P := red G Z
  let T := P.filter fun A => (S ∩ A).Nonempty
  have hOrd := hJ.subset_ordinary hJG hS
  have hxO := hOrd hx
  have hPne : P.Nonempty := by
    by_contra hn
    have hr := l66_preserve hxO
    change red G (s.left.erase x) = red G s.left ∪ P at hr
    rw [not_nonempty_iff_eq_empty.mp hn,union_empty] at hr
    exact hNew hr
  have hSize : 5 < S.card := by
    have he := card_le_card (s := nb J S x) (t := S.erase x)
      (fun _ hv => mem_erase.mpr ⟨(mem_nb.mp hv).2.ne.symm,(mem_nb.mp hv).1⟩)
    rw [h5,card_erase_of_mem hx] at he
    omega
  obtain ⟨rx,nh⟩ := (s.critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 h5
  have hNx := (State.releasable_support hG hs (hS hx) rx).2.1.symm.trans nh.symm
  obtain ⟨hT2,hCov⟩ := criticalDeletionPartition hJ hJG hOrd hx h5 hSize hNx hPne
  change T.card = 2 at hT2
  change S.erase x ⊆ covered T at hCov
  obtain ⟨A,B,hAB,hT⟩ := card_eq_two.mp hT2
  have hTA : A ∈ T := hT.symm ▸ mem_insert_self _ _
  have hTB : B ∈ T := hT.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hAP := (mem_filter.mp hTA).1
  have hBP := (mem_filter.mp hTB).1
  have htp : T ⊆ P := filter_subset _ _
  have hp := red_packing (G := G) Z
  have hPT := hp.sub htp
  let U := unpacked Z (P \ T)
  have hSZ : S.erase x ⊆ U := by
    intro v hv
    obtain ⟨hvx,hvS⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx,hOrd hvS⟩,?_⟩
    rintro he
    obtain ⟨D,hD,hvD⟩ := mem_covered.mp he
    exact (mem_sdiff.mp hD).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hD).1,⟨v,mem_inter.mpr ⟨hvS,hvD⟩⟩⟩)
  have hRes : P \ (P \ T) = T := by
    ext v
    simp only [mem_sdiff]
    exact ⟨by tauto,fun hv => ⟨htp hv,fun he => he.2 hv⟩⟩
  have hU : Packing G U T := by
    rw [← hRes]
    exact hp.residual sdiff_subset
  have hCross := selectedCrossBound (feasible_of_maximizing hp (red_maximizes (G := G) Z)) htp
  change (packingCrossEdges G U T).card ≤ T.card at hCross
  have hCover : S.erase x ⊆ A ∪ B := by
    rw [hT] at hCov
    simpa [covered] using hCov
  have hUn : x ∉ U := fun hn => notMem_erase _ _ (mem_sdiff.mp hn).1
  rw [hT] at hU hCross
  rw [card_pair hAB] at hCross
  obtain ⟨hSAB,h9,h19,h2⟩ := criticalTwoPacks hJ hJG hSZ hUn hx h5 hU hAB
    (mem_filter.mp hTA).2 (mem_filter.mp hTB).2 hCover hCross
  obtain ⟨e⟩ := critical_nine_is_o5 h1 hG hs hJ hJG hS h9 h19 hShare
  have hind := l64_induced hG hs hJ hJG hS e hShare
  have eG : O5Copy G S :=
    (BK.O5Copy.mk ((BK.O5Copy.vertices e)) ((BK.O5Copy.vertexSet e)) (fun i j => (hind _ (e.mem i) _ (e.mem j)).trans ((BK.O5Copy.adj e) i j)))
  exact ⟨hOrd,⟨eG⟩,(saturatedRedPair hJG hOrd hx hNx hSAB hAB hAP hBP h2).2⟩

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

lemma IsolatedO5.erase_of_notMem {Y S : Finset V} {y : V}
    (h : IsolatedO5 G Y S) (hy : y ∈ ordinary G Y) (hn : y ∉ S) :
    IsolatedO5 G (Y.erase y) S := by
  obtain ⟨hS,⟨e⟩,hAnt⟩ := h
  have hSY : S ⊆ Y.erase y := fun _ hv =>
    mem_erase.mpr ⟨fun he => hn (he ▸ hv),(mem_sdiff.mp (hS hv)).1⟩
  refine ⟨e.critical.subset_ordinary le_rfl hSY,⟨e⟩,?_⟩
  intro u hu v hv huv
  have hr := l66_preserve hy
  obtain ⟨hvO,hvS⟩ := mem_sdiff.mp hv
  obtain ⟨hvY,hvR⟩ := mem_sdiff.mp hvO
  rw [hr] at hvR
  exact hAnt u hu v (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_of_mem_erase hvY,fun he =>
      hvR (covered_mono (subset_union_left (s₂ := red G ((ordinary G Y).erase y))) he)⟩,hvS⟩) huv

private lemma isolatedCount_eq_zero {Y : Finset V} :
    isolatedO5Count G Y = 0 ↔ ∀ C, ¬ IsolatedO5 G Y C := by
  classical
  unfold isolatedO5Count
  rw [card_eq_zero]
  simp

private lemma ordinaryMap {Y Z : Finset V} (hZY : Z ⊆ Y) (hR : red G Y ⊆ red G Z) :
    ordinary G Z ⊆ ordinary G Y :=
  fun _ hv => mem_sdiff.mpr ⟨hZY (mem_sdiff.mp hv).1,fun hc =>
    (mem_sdiff.mp hv).2 (covered_mono hR hc)⟩

private lemma IsolatedO5.high_cover {Y C : Finset V} (hC : IsolatedO5 G Y C)
    (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2) :
    C.erase ((BK.O5Copy.vertices e) i) ⊆ covered (red G (Y.erase ((BK.O5Copy.vertices e) i))) := by
  have hRem : o5LeftRemnant i ∪ o5RightRemnant = univ.erase i := by
    have hh : ∀ j : Fin 9, j.val < 2 →
        o5LeftRemnant j ∪ o5RightRemnant = univ.erase j := by decide
    exact hh i hi
  have heq : (o5LeftRemnant i).map (BK.O5Copy.vertices e) ∪ o5RightRemnant.map (BK.O5Copy.vertices e) =
      C.erase ((BK.O5Copy.vertices e) i) := by
    rw [← map_union,hRem,map_erase,(BK.O5Copy.vertexSet e)]
  rw [l66_of_isolated hC e i hi,← heq]
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · exact mem_covered.mpr ⟨_,mem_union_right _ (mem_insert_self _ _),hv⟩
  · exact mem_covered.mpr ⟨_,mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)),hv⟩

theorem l67_preservation_of_zero (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (K : MarkIndexing F M)
    {H : Bool → Finset V} {root base s t : State G}
    (hs : K.ReducedState H root base s) (ht : K.BalancedState H root base t)
    (hzero : s.isolatedO5Total = 0)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x y : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v)
    (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hContact : ∃ v ∈ (ordinary G s.left).erase x, G.Adj y v) :
    K.ReducedState H root base t ∧ red G t.left = red G s.left := by
  have hP := F.primary s hs.1.1.1
  obtain ⟨htL,_,hyR,htP,hyRel,hyL⟩ := replacementInfo hG hP hd
  have ⟨hRO,hRR⟩ := replacement_opposite hG hP hd hyQ
  have hRCount : isolatedO5Count G t.right = isolatedO5Count G s.right := by
    unfold isolatedO5Count
    congr 1
    ext C
    simp only [mem_filter,mem_univ,true_and,IsolatedO5,hRO]
  have hSL : isolatedO5Count G s.left = 0 := by
    unfold State.isolatedO5Total at hzero
    omega
  have hSR : isolatedO5Count G s.right = 0 := by
    unfold State.isolatedO5Total at hzero
    omega
  have hNone := (isolatedCount_eq_zero (G := G)).mp hSL
  have hRold : red G (s.left.erase x) = red G s.left := by
    by_contra hne
    exact hNone S (l66_necessity h1 hG hP hJ hJG hS hx h5 hShare hne)
  have hOrdEq : ordinary G (s.left.erase x) = (ordinary G s.left).erase x := by
    ext v
    simp only [ordinary,unpacked,hRold,mem_sdiff,mem_erase]
    tauto
  have hyOld : y ∉ s.left.erase x := fun hm =>
    disjoint_left.mp s.sepSides (mem_of_mem_erase hm) hyR
  have hMid : t.left.erase y = s.left.erase x := by rw [htL,erase_insert hyOld]
  have hyOrd := (releasable_support hG htP hyL hyRel).1
  have hRA : red G t.left ⊆ red G (t.left.erase y) := by
    rw [l66_preserve hyOrd]
    exact subset_union_left
  have hTnone (C : Finset V) : ¬ IsolatedO5 G t.left C := by
    intro hC
    by_cases hyC : y ∈ C
    swap
    · have hIC := hC.erase_of_notMem hyOrd hyC
      rw [hMid] at hIC
      exact hNone C (l66_no_new_when_unchanged hG hP hJ hJG hS hx h5 hShare hRold hIC)
    obtain ⟨e⟩ := hC.2.1
    obtain ⟨i,hei⟩ := e.exists_vertex hyC
    have hNeighbors : nb G (ordinary G t.left) y ⊆ C := by
      intro v hv
      by_contra hn
      obtain ⟨hvO,hAdj⟩ := mem_nb.mp hv
      exact hC.2.2 y hyC v (mem_sdiff.mpr ⟨hvO,hn⟩) hAdj
    have hNbC : nb G C y = nb G (ordinary G t.left) y := by
      refine Subset.antisymm (nb_mono hC.1 y) ?_
      intro v hv
      exact mem_nb.mpr ⟨hNeighbors hv,(mem_nb.mp hv).2⟩
    have hi5 : (nb G C ((BK.O5Copy.vertices e) i)).card = 5 := by
      rw [hei,hNbC,← (releasable_support hG htP hyL hyRel).2.1]
      exact (releasable_support hG htP hyL hyRel).2.2.1
    have hi : i.val < 2 := by
      rw [e.degree] at hi5
      split at hi5 <;> omega
    have hCover := hC.high_cover e i hi
    rw [hei,hMid] at hCover
    obtain ⟨v,hv,hvAdj⟩ := hContact
    have hvMid : v ∈ ordinary G (t.left.erase y) := by rwa [hMid,hOrdEq]
    have hvOrd : v ∈ ordinary G t.left :=
      ordinaryMap (erase_subset _ _) hRA hvMid
    have hvC := hNeighbors (mem_nb.mpr ⟨hvOrd,hvAdj⟩)
    exact (mem_sdiff.mp (hMid ▸ hvMid)).2 (hCover (mem_erase.mpr ⟨hvAdj.ne.symm,hvC⟩))
  have hT0 := (isolatedCount_eq_zero (G := G)).mpr hTnone
  have he : t.isolatedO5Total = s.isolatedO5Total := by
    unfold State.isolatedO5Total
    rw [hT0,hRCount,hSL]
  rw [hMid,hRold] at hRA
  have hlt := hs.2.2 t ht he
  have hcard : (red G s.left).card ≤ (red G t.left).card := by
    unfold State.redTotal at hlt
    omega
  have heR := eq_of_subset_of_card_le hRA hcard
  refine ⟨⟨ht,fun u hu => he.symm ▸ hs.2.1 u hu,?_⟩,heR⟩
  intro u hu huEq
  have hEq : t.redTotal = s.redTotal := by unfold State.redTotal; rw [heR,hRR]
  exact hEq.symm ▸ hs.2.2 u hu (huEq.trans he)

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



end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro V _ _ G _ catalog J _
  exact BK.l67_preservation_of_zero

