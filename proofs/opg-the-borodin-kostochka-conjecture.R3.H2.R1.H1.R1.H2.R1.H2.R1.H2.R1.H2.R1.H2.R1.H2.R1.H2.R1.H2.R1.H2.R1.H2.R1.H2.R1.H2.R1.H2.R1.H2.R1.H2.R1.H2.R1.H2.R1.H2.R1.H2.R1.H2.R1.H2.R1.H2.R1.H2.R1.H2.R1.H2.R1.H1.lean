import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- From B0.lean. -/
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

lemma Clq.sub {S T : Finset V} (h : Clq G T) (hs : S ⊆ T) : Clq G S :=
  fun a ha b hb => h a (hs ha) b (hs hb)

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

/- From B2.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma eq_or_of_mem_pair {a b x : V} (h : x ∈ ({a, b} : Finset V)) : x = a ∨ x = b := by
  simpa using h

lemma two_common {A B : Finset (Fin 8)} (hA : 5 ≤ A.card) (hB : 5 ≤ B.card) : 2 ≤ (A ∩ B).card := by
  have h1 := card_union_add_card_inter A B
  have h2 : (A ∪ B).card ≤ 8 := by simpa using card_le_univ (A ∪ B)
  omega

/-- Adding edges only (no new vertices). -/
lemma Host.addE (hG : Host G) (R : Finset V) (hR : 0 < (univ \ R).card)
    (K : V → V → Prop) [DecidableRel K] (hKs : ∀ a b, K a b → K b a) (hKi : ∀ a, ¬ K a a)
    (hd : ∀ v ∈ R, (R.filter fun u => G.Adj v u ∨ K v u).card ≤ 9)
    (hcl : ∀ S ⊆ R, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ K a b) → S.card ≤ 8) :
    ∃ c : V → Fin 8, PC G R c ∧ ∀ a ∈ R, ∀ b ∈ R, K a b → c a ≠ c b := by
  obtain ⟨c, -, h, h', -⟩ := hG.mod (ι := Empty) R K hKs hKi
    (fun _ => ∅) (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (by simpa using hR)
    (by
      intro v hv
      have : (univ.filter fun i : Empty => v ∈ (∅ : Finset V)).card = 0 := by simp
      rw [this]
      exact hd v hv)
    (fun i => i.elim)
    (by
      intro S I hSR hS _ _
      have : I.card = 0 := by simp [Finset.eq_empty_of_isEmpty I]
      rw [this]
      exact hcl S hSR hS)
  exact ⟨c, h, h'⟩

/-- Degree bookkeeping: new edges are paid for by lost neighbours. -/
lemma Host.pay (hG : Host G) {R : Finset V} {K : V → V → Prop} [DecidableRel K] {v : V}
    (A B : Finset V) (hA : ∀ u ∈ R, K v u → u ∈ A) (hB : ∀ u ∈ B, u ∉ R ∧ G.Adj v u)
    (h : A.card ≤ B.card) : (R.filter fun u => G.Adj v u ∨ K v u).card ≤ 9 := by
  have h1 : (R.filter fun u => G.Adj v u ∨ K v u) ⊆ nb G R v ∪ A := by
    intro x hx
    rw [mem_filter] at hx
    rcases hx.2 with h | h
    · exact mem_union_left _ (mem_nb.mpr ⟨hx.1, h⟩)
    · exact mem_union_right _ (hA x hx.1 h)
  have h2 := hG.deg v
  rw [nb_univ_split R v] at h2
  have h3 : B ⊆ nb G (univ \ R) v := by
    intro x hx
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (hB x hx).1⟩, (hB x hx).2⟩
  have h4 := card_le_card h1
  have h5 := card_union_le (nb G R v) A
  have h6 := card_le_card h3
  omega

/-- A nine-clique with its clique property contradicts the host. -/
lemma Host.no9 (hG : Host G) {S : Finset V} (h : Clq G S) (h9 : 9 ≤ S.card) : False := by
  have := hG.clq S h; omega

/-- The single new edge `z z'`. -/
def pr (z z' : V) : V → V → Prop := fun a b => (a = z ∧ b = z') ∨ (a = z' ∧ b = z)

instance (z z' : V) : DecidableRel (pr z z') := fun a b => by unfold pr; infer_instance

lemma pr_symm (z z' : V) : ∀ a b, pr z z' a b → pr z z' b a := by unfold pr; tauto

lemma pr_irrefl {z z' : V} (h : z ≠ z') : ∀ a, ¬ pr z z' a a := by
  rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact h (h1.symm.trans h2)
  · exact h (h2.symm.trans h1)

section single

variable {N C : Finset V} {p q : V}

lemma Host.l23s1 (hG : Host G) (h9 : N.card = 9) (hC : C ⊆ N) (hCc : C.card = 7)
    (hu : ∀ u ∈ C, ∀ v ∈ N, v ≠ u → G.Adj u v) (hp : p ∈ N \ C) (hq : q ∈ N \ C) (hpq : p ≠ q)
    (hadj : ¬ G.Adj p q) (hNC : ∀ x ∈ N \ C, x = p ∨ x = q)
    {c : V → Fin 8} (hc : PC G (univ \ N) c) :
    ∀ u ∈ C, (nb G (univ \ N) u).card = 1 ∧
      ∀ u' ∈ C, ∀ x ∈ nb G (univ \ N) u, ∀ x' ∈ nb G (univ \ N) u', c x = c x' := by
  have s5 : ∀ v ∈ N \ C, 5 ≤ (lst G (univ \ N) c v).card := by
    intro v hv
    have hv' := mem_sdiff.mp hv
    have h1 := hG.lst_ge N c v
    have h2 : C ⊆ nb G N v := by
      intro x hx
      refine mem_nb.mpr ⟨hC hx, (hu x hx v hv'.1 ?_).symm⟩
      rintro rfl; exact hv'.2 hx
    have := card_le_card h2
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (two_common (s5 p hp) (s5 q hq)))
  rw [mem_inter] at ha
  have r := hG.l22 hC hu hc (d := fun _ => a) (by
      intro x hx y hy hxy
      exfalso
      rcases hNC x hx with h1 | h1 <;> rcases hNC y hy with h2 | h2
      · exact hxy.ne (h1.trans h2.symm)
      · exact hadj (h1 ▸ h2 ▸ hxy)
      · exact hadj (h1 ▸ h2 ▸ hxy).symm
      · exact hxy.ne (h1.trans h2.symm)) (by
      intro i hi
      rcases hNC i hi with h1 | h1
      · rw [h1]; exact ha.1
      · rw [h1]; exact ha.2) hp hq hpq rfl
  obtain ⟨r1, r2, -, -⟩ := r
  have hN : ∀ u ∈ C, (nb G N u).card = 8 := by
    intro u hu'
    have : nb G N u = N.erase u := by
      ext x
      rw [mem_nb, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.ne', h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, hu u hu' x h2 h1⟩
    rw [this, card_erase_of_mem (hC hu'), h9]
  have h1 : ∀ u ∈ C, (nb G (univ \ N) u).card = 1 := by
    intro u hu'
    have a1 := r1 u hu'
    have a2 := hN u hu'
    have := (hG.tight (W := N) (c := c) (i := u) (by omega)).1
    omega
  intro u hu'
  refine ⟨h1 u hu', ?_⟩
  intro u' hu'' x hx x' hx'
  have a1 : c x ∉ lst G (univ \ N) c u := by
    intro h
    rw [mem_nb] at hx
    exact mem_lst.mp h x hx.1 hx.2 rfl
  rw [r2 u hu' u' hu''] at a1
  obtain ⟨y, hy⟩ := card_eq_one.mp (h1 u' hu'')
  rw [hy, mem_singleton] at hx'
  rw [lst, hy, image_singleton, mem_sdiff, not_and, not_not, mem_singleton] at a1
  rw [hx']; exact a1 (mem_univ _)

lemma Host.l23s (hG : Host G) (h9 : N.card = 9) (hC : C ⊆ N) (hCc : C.card = 7)
    (hu : ∀ u ∈ C, ∀ v ∈ N, v ≠ u → G.Adj u v) (hp : p ∈ N \ C) (hq : q ∈ N \ C) (hpq : p ≠ q)
    (hadj : ¬ G.Adj p q) (hNC : ∀ x ∈ N \ C, x = p ∨ x = q) : False := by
  have hp' := mem_sdiff.mp hp
  have hq' := mem_sdiff.mp hq
  have hEpos : 0 < (univ \ (univ \ N)).card := by
    rw [sdiff_sdiff_right_self]; exact card_pos.mpr ⟨p, by simpa using hp'.1⟩
  obtain ⟨c0, hc0⟩ := hG.col (univ \ N) hEpos
  have base := fun {c : V → Fin 8} (hc : PC G (univ \ N) c) =>
    hG.l23s1 h9 hC hCc hu hp hq hpq hadj hNC hc
  have h1 : ∀ u ∈ C, (nb G (univ \ N) u).card = 1 := fun u hu' => (base hc0 u hu').1
  have hCq : Clq G C := fun a ha b hb hab => hu a ha b (hC hb) hab.symm
  set Z := C.biUnion fun u => nb G (univ \ N) u with hZ
  have hZE : ∀ z ∈ Z, z ∉ N ∧ ∃ u ∈ C, G.Adj u z := by
    intro z hz
    obtain ⟨u, hu', hz⟩ := mem_biUnion.mp hz
    rw [mem_nb, mem_sdiff] at hz
    exact ⟨hz.1.2, u, hu', hz.2⟩
  have hZu : ∀ u ∈ C, ∃ z ∈ Z, G.Adj u z := by
    intro u hu'
    obtain ⟨z, hz⟩ := card_pos.mp (by rw [h1 u hu']; norm_num : 0 < (nb G (univ \ N) u).card)
    exact ⟨z, mem_biUnion.mpr ⟨u, hu', hz⟩, (mem_nb.mp hz).2⟩
  have hsame : ∀ {c : V → Fin 8}, PC G (univ \ N) c → ∀ z ∈ Z, ∀ z' ∈ Z, c z = c z' := by
    intro c hc z hz z' hz'
    obtain ⟨u, hu', hz⟩ := mem_biUnion.mp hz
    obtain ⟨u', hu'', hz'⟩ := mem_biUnion.mp hz'
    exact (base hc u hu').2 u' hu'' z hz z' hz'
  have hZi : ∀ z ∈ Z, ∀ z' ∈ Z, ¬ G.Adj z z' := by
    intro z hz z' hz' h
    exact hc0 z (mem_sdiff.mpr ⟨mem_univ _, (hZE z hz).1⟩) z'
      (mem_sdiff.mpr ⟨mem_univ _, (hZE z' hz').1⟩) h (hsame hc0 z hz z' hz')
  by_cases hone : ∃ z, ∀ z' ∈ Z, z' = z
  · -- a single exterior neighbour
    obtain ⟨z, hz⟩ := hone
    have hzC : ∀ u ∈ C, G.Adj z u := by
      intro u hu'
      obtain ⟨z', h, h'⟩ := hZu u hu'
      rw [hz z' h] at h'
      exact h'.symm
    have hzZ : z ∈ Z := by
      obtain ⟨u, hu'⟩ := card_pos.mp (by omega : 0 < C.card)
      obtain ⟨z', h, -⟩ := hZu u hu'
      exact hz z' h ▸ h
    have hzN := (hZE z hzZ).1
    have hznot : ∀ x ∈ N \ C, ¬ G.Adj z x := by
      intro x hx hzx
      have hx' := mem_sdiff.mp hx
      have hxC : ∀ u ∈ C, G.Adj x u := fun u hu' => (hu u hu' x hx'.1 (by
        rintro rfl; exact hx'.2 hu')).symm
      refine hG.no9 (S := insert z (insert x C)) ?_ ?_
      · refine (hCq.insert fun u hu' _ => hxC u hu').insert ?_
        intro u hu' _
        rcases mem_insert.mp hu' with h | h
        · exact h ▸ hzx
        · exact hzC u h
      · rw [card_insert_of_notMem, card_insert_of_notMem hx'.2, hCc]
        rw [mem_insert, not_or]
        refine ⟨?_, fun h => hzN (hC h)⟩
        rintro rfl; exact hzN hx'.1
    set W := insert z N with hW
    have hpW : 0 < (univ \ (univ \ W)).card := by
      rw [sdiff_sdiff_right_self]; exact card_pos.mpr ⟨p, by simp [hW, hp'.1]⟩
    obtain ⟨c, hc⟩ := hG.col (univ \ W) hpW
    have few : ∀ x, x ∉ C → (∀ u ∈ C, G.Adj x u) → (nb G (univ \ W) x).card ≤ 2 := by
      intro x hx hxC
      have h2 := hG.deg x
      rw [nb_univ_split W x] at h2
      have h3 : C ⊆ nb G W x := fun u hu' => mem_nb.mpr ⟨mem_insert_of_mem (hC hu'), hxC u hu'⟩
      have := card_le_card h3
      omega
    have hxC : ∀ x ∈ N \ C, ∀ u ∈ C, G.Adj x u := fun x hx u hu' =>
      (hu u hu' x (mem_sdiff.mp hx).1 (by rintro rfl; exact (mem_sdiff.mp hx).2 hu')).symm
    obtain ⟨a, ha⟩ : ∃ a : Fin 8, a ∉ ((nb G (univ \ W) p).image c ∪ (nb G (univ \ W) q).image c) ∪
        (nb G (univ \ W) z).image c := by
      by_contra hcon
      push Not at hcon
      have h2 : (univ : Finset (Fin 8)) ⊆ ((nb G (univ \ W) p).image c ∪
        (nb G (univ \ W) q).image c) ∪ (nb G (univ \ W) z).image c := fun a _ => hcon a
      have h3 := card_le_card h2
      rw [card_univ, Fintype.card_fin] at h3
      have h4 := card_union_le ((nb G (univ \ W) p).image c ∪ (nb G (univ \ W) q).image c)
        ((nb G (univ \ W) z).image c)
      have h5 := card_union_le ((nb G (univ \ W) p).image c) ((nb G (univ \ W) q).image c)
      have k1 := few p hp'.2 (hxC p hp)
      have k2 := few q hq'.2 (hxC q hq)
      have k3 := few z (fun h => hzN (hC h)) hzC
      have h6 : ((nb G (univ \ W) p).image c).card ≤ _ := card_image_le
      have h7 : ((nb G (univ \ W) q).image c).card ≤ _ := card_image_le
      have h8 : ((nb G (univ \ W) z).image c).card ≤ _ := card_image_le
      omega
    simp only [mem_union, not_or] at ha
    obtain ⟨f, hf1, hf2⟩ := hall C (fun _ => (univ : Finset (Fin 8)).erase a) 0 (by
      intro X hX
      rcases X.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h]; simp
      · refine le_trans (card_le_card hX) ?_
        refine le_trans ?_ (card_le_card (subset_biUnion_of_mem _ hx))
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hCc])
    have hout : ∀ x ∈ W, x ∉ C → x = z ∨ x = p ∨ x = q := by
      intro x hx hxC
      rcases mem_insert.mp hx with h | h
      · exact Or.inl h
      · exact Or.inr (hNC x (mem_sdiff.mpr ⟨h, hxC⟩))
    refine hG.no_ext (W := W) hc (d := fun v => if v ∈ C then f v else a) ?_ ?_
    · intro x hx y hy hxy
      by_cases h1 : x ∈ C
      · by_cases h2 : y ∈ C
        · simp only [if_pos h1, if_pos h2]; exact fun h => hxy.ne (hf2 x h1 y h2 h)
        · simp only [if_pos h1, if_neg h2]; exact (mem_erase.mp (hf1 x h1)).1
      · by_cases h2 : y ∈ C
        · simp only [if_neg h1, if_pos h2]; exact (mem_erase.mp (hf1 y h2)).1.symm
        · exfalso
          rcases hout x hx h1 with e1 | e1 | e1 <;> rcases hout y hy h2 with e2 | e2 | e2 <;>
            rw [e1, e2] at hxy
          · exact hxy.ne rfl
          · exact hznot p hp hxy
          · exact hznot q hq hxy
          · exact hznot p hp hxy.symm
          · exact hxy.ne rfl
          · exact hadj hxy
          · exact hznot q hq hxy.symm
          · exact hadj hxy.symm
          · exact hxy.ne rfl
    · intro i hi
      by_cases h1 : i ∈ C
      · simp only [if_pos h1]
        refine mem_lst.mpr ?_
        intro u hu' hadj'
        exfalso
        rw [hW, mem_sdiff, mem_insert, not_or] at hu'
        have : u ∈ Z := mem_biUnion.mpr ⟨i, h1, mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hu'.2.2⟩, hadj'⟩⟩
        exact hu'.2.1 (hz u this)
      · simp only [if_neg h1]
        refine mem_lst.mpr ?_
        intro u hu' hadj' he
        rcases hout i hi h1 with e | e | e <;> rw [e] at hadj'
        · exact ha.2 (mem_image.mpr ⟨u, mem_nb.mpr ⟨hu', hadj'⟩, he⟩)
        · exact ha.1.1 (mem_image.mpr ⟨u, mem_nb.mpr ⟨hu', hadj'⟩, he⟩)
        · exact ha.1.2 (mem_image.mpr ⟨u, mem_nb.mpr ⟨hu', hadj'⟩, he⟩)
  · -- several exterior neighbours
    push Not at hone
    have hlost : ∀ z ∈ Z, ∃ u ∈ C, G.Adj z u := by
      intro z hz
      obtain ⟨-, u, hu', h⟩ := hZE z hz
      exact ⟨u, hu', h.symm⟩
    have hY : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ Y : Finset V, Y ⊆ univ \ N ∧ Y.card = 7 ∧ Clq G Y ∧
        ∀ y ∈ Y, G.Adj z y ∧ G.Adj z' y := by
      intro z hz z' hz' hzz
      by_contra hcon
      have hsep := hG.addE (univ \ N) hEpos
        (pr z z') (pr_symm z z') (pr_irrefl hzz)
      suffices hs : _ ∧ _ by
        obtain ⟨c, hc, hcK⟩ := hsep hs.1 hs.2
        exact hcK z (mem_sdiff.mpr ⟨mem_univ _, (hZE z hz).1⟩) z'
          (mem_sdiff.mpr ⟨mem_univ _, (hZE z' hz').1⟩) (Or.inl ⟨rfl, rfl⟩) (hsame hc z hz z' hz')
      constructor
      · intro v hv
        by_cases h1 : v = z
        · obtain ⟨u, hu', h⟩ := hlost z hz
          refine hG.pay (K := pr z z') {z'} {u} ?_ ?_ (by simp)
          · rintro w - (⟨-, h⟩ | ⟨h, h'⟩)
            · exact mem_singleton.mpr h
            · exact absurd (h1.symm.trans h) hzz
          · intro w hw
            rw [mem_singleton.mp hw, h1]
            exact ⟨fun h => (mem_sdiff.mp h).2 (hC hu'), h⟩
        · by_cases h2 : v = z'
          · obtain ⟨u, hu', h⟩ := hlost z' hz'
            refine hG.pay (K := pr z z') {z} {u} ?_ ?_ (by simp)
            · rintro w - (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h h1
              · exact mem_singleton.mpr h
            · intro w hw
              rw [mem_singleton.mp hw, h2]
              exact ⟨fun h => (mem_sdiff.mp h).2 (hC hu'), h⟩
          · refine hG.pay (K := pr z z') ∅ ∅ ?_ (by simp) (by simp)
            rintro w - (⟨h, -⟩ | ⟨h, -⟩)
            · exact absurd h h1
            · exact absurd h h2
      · intro S hSE hS
        by_contra hS9
        push Not at hS9
        have hrest : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (a = z ∧ b = z' ∨ a = z' ∧ b = z) → G.Adj a b :=
          fun a ha b hb hab h => (hS a ha b hb hab).resolve_right h
        have hzS : z ∈ S := by
          by_contra h
          exact absurd hS9 (not_lt.mpr (hG.clq S fun a ha b hb hab => hrest a ha b hb hab (by
            rintro (⟨h1, -⟩ | ⟨-, h1⟩)
            · exact h (h1 ▸ ha)
            · exact h (h1 ▸ hb))))
        have hzS' : z' ∈ S := by
          by_contra h
          exact absurd hS9 (not_lt.mpr (hG.clq S fun a ha b hb hab => hrest a ha b hb hab (by
            rintro (⟨-, h1⟩ | ⟨h1, -⟩)
            · exact h (h1 ▸ hb)
            · exact h (h1 ▸ ha))))
        have hc7 : 7 ≤ ((S.erase z).erase z').card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hzz.symm, hzS'⟩), card_erase_of_mem hzS]; omega
        obtain ⟨Y, hYS, hYc⟩ := exists_subset_card_eq hc7
        have hYm : ∀ y ∈ Y, y ≠ z' ∧ y ≠ z ∧ y ∈ S := by
          intro y hy
          have := hYS hy
          rw [mem_erase, mem_erase] at this
          exact this
        refine hcon ⟨Y, fun y hy => hSE (hYm y hy).2.2, hYc, ?_, ?_⟩
        · intro a ha b hb hab
          refine hrest a (hYm a ha).2.2 b (hYm b hb).2.2 hab ?_
          rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact (hYm a ha).2.1 h
          · exact (hYm a ha).1 h
        · intro y hy
          obtain ⟨y1, y2, y3⟩ := hYm y hy
          constructor
          · refine hrest z hzS y y3 y2.symm ?_
            rintro (⟨-, h⟩ | ⟨-, h⟩)
            · exact y1 h
            · exact y2 h
          · refine hrest z' hzS' y y3 y1.symm ?_
            rintro (⟨-, h⟩ | ⟨-, h⟩)
            · exact y1 h
            · exact y2 h
    have hdz : ∀ z ∈ Z, (nb G C z).card + (nb G (univ \ N) z).card ≤ 9 := by
      intro z _
      have h2 := hG.deg z
      rw [nb_univ_split N z] at h2
      have := card_le_card (nb_mono (G := G) hC z)
      omega
    have two : ∀ z ∈ Z, (nb G C z).card ≤ 2 := by
      intro z hz
      obtain ⟨z', hz', hne⟩ := hone z
      obtain ⟨Y, hYE, hYc, -, hYa⟩ := hY z hz z' hz' hne.symm
      have h2 : Y ⊆ nb G (univ \ N) z := fun y hy => mem_nb.mpr ⟨hYE hy, (hYa y hy).1⟩
      have := card_le_card h2
      have := hdz z hz
      omega
    have h4 : 4 ≤ Z.card := by
      have h2 : C ⊆ Z.biUnion fun z => nb G C z := by
        intro u hu'
        obtain ⟨z, hz, h⟩ := hZu u hu'
        exact mem_biUnion.mpr ⟨z, hz, mem_nb.mpr ⟨hu', h.symm⟩⟩
      have h3 := card_le_card h2
      have h5 : (Z.biUnion fun z => nb G C z).card ≤ Z.card * 2 := card_biUnion_le_card_mul _ _ _ two
      omega
    obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < Z.card)
    obtain ⟨z', hz', hne⟩ := hone z
    obtain ⟨Y, hYE, hYc, hYq, hYa⟩ := hY z hz z' hz' hne.symm
    have h2 : 1 < ((Z.erase z).erase z').card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hz'⟩), card_erase_of_mem hz]; omega
    obtain ⟨t1, ht1, t2, ht2, ht⟩ := one_lt_card.mp h2
    have six : ∀ t ∈ (Z.erase z).erase z', 6 ≤ (nb G Y t).card ∧ t ≠ z ∧ t ≠ z' ∧ t ∉ Y := by
      intro t ht'
      rw [mem_erase, mem_erase] at ht'
      obtain ⟨Y', hYE', hYc', -, hYa'⟩ := hY z hz t ht'.2.2 ht'.2.1.symm
      have h3 : Y ∪ Y' ⊆ nb G (univ \ N) z := by
        intro y hy
        rcases mem_union.mp hy with h | h
        · exact mem_nb.mpr ⟨hYE h, (hYa y h).1⟩
        · exact mem_nb.mpr ⟨hYE' h, (hYa' y h).1⟩
      have h5 := card_le_card h3
      have h6 := hdz z hz
      obtain ⟨u, hu', h⟩ := hlost z hz
      have h7 : 0 < (nb G C z).card := card_pos.mpr ⟨u, mem_nb.mpr ⟨hu', h⟩⟩
      have h8 := card_union_add_card_inter Y Y'
      have h9' : Y ∩ Y' ⊆ nb G Y t := by
        intro y hy
        rw [mem_inter] at hy
        exact mem_nb.mpr ⟨hy.1, (hYa' y hy.2).2⟩
      have := card_le_card h9'
      refine ⟨by omega, ht'.2.1, ht'.1, ?_⟩
      intro h'
      exact hZi z hz t ht'.2.2 (hYa t h').1
    obtain ⟨a1, a2, a3, a4⟩ := six t1 ht1
    obtain ⟨b1, b2, b3, b4⟩ := six t2 ht2
    have hdis : Disjoint (nb G Y t1) (nb G Y t2) := by
      rw [disjoint_left]
      intro y hy hy'
      rw [mem_nb] at hy hy'
      have h3 : insert t1 (insert t2 (insert z (insert z' (Y.erase y)))) ⊆ nb G univ y := by
        intro x hx
        refine mem_nb.mpr ⟨mem_univ _, ?_⟩
        simp only [mem_insert, mem_erase] at hx
        rcases hx with h | h | h | h | h
        · exact h ▸ hy.2.symm
        · exact h ▸ hy'.2.symm
        · exact h ▸ (hYa y hy.1).1.symm
        · exact h ▸ (hYa y hy.1).2.symm
        · exact hYq y hy.1 x h.2 (Ne.symm h.1)
      have h5 := card_le_card h3
      have hz1 : z ∉ Y := fun h => (hYa z h).1.ne rfl
      have hz2 : z' ∉ Y := fun h => (hYa z' h).2.ne rfl
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_erase_of_mem hy.1, hYc] at h5
      · have := hG.deg y; omega
      · exact fun h => hz2 (mem_of_mem_erase h)
      · simp only [mem_insert, mem_erase, not_or]; exact ⟨hne.symm, fun h => hz1 h.2⟩
      · simp only [mem_insert, mem_erase, not_or]; exact ⟨b2, b3, fun h => b4 h.2⟩
      · simp only [mem_insert, mem_erase, not_or]; exact ⟨ht, a2, a3, fun h => a4 h.2⟩
    have h3 : (nb G Y t1 ∪ nb G Y t2).card ≤ Y.card :=
      card_le_card (union_subset (nb_sub _ _) (nb_sub _ _))
    rw [card_union_of_disjoint hdis] at h3
    omega

end single

end BK

/- From B3.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Lemma 2.2 for a partial list colouring with a repeated colour. -/
lemma Host.l22one (hG : Host G) {U C : Finset V} (hC : C ⊆ U)
    (hu : ∀ u ∈ C, ∀ v ∈ U, v ≠ u → G.Adj u v) (h2 : 2 ≤ C.card) {c : V → Fin 8}
    (hc : PC G (univ \ U) c) {B' : Finset V} (hB : B' ⊆ U \ C) {d : V → Fin 8} (hd : PC G B' d)
    (hl : ∀ i ∈ B', d i ∈ lst G (univ \ U) c i) {p q : V} (hp : p ∈ B') (hq : q ∈ B')
    (hpq : p ≠ q) (he : d p = d q) :
    (∀ u ∈ C, (lst G (univ \ U) c u).card + 2 = U.card) ∧
    (∀ u ∈ C, ∀ u' ∈ C, lst G (univ \ U) c u = lst G (univ \ U) c u') ∧
    ∀ u ∈ C, ∀ v ∈ B', d v ∈ lst G (univ \ U) c u := by
  obtain ⟨d', h1, h2, h3⟩ := hG.l22e hC hu h2 hB hd hl
  obtain ⟨r1, r2, r3, -⟩ := hG.l22 hC hu hc h1 h2 (hB hp) (hB hq) hpq (by rw [h3 p hp, h3 q hq, he])
  exact ⟨r1, r2, fun u hu' v hv => h3 v hv ▸ r3 u hu' v (hB hv)⟩

/-- Two distinct repeated pairs are impossible. -/
lemma Host.l22two (hG : Host G) {U C : Finset V} (hC : C ⊆ U)
    (hu : ∀ u ∈ C, ∀ v ∈ U, v ≠ u → G.Adj u v) (h2 : 2 ≤ C.card) {c : V → Fin 8}
    (hc : PC G (univ \ U) c) {B' : Finset V} (hB : B' ⊆ U \ C) {d : V → Fin 8} (hd : PC G B' d)
    (hl : ∀ i ∈ B', d i ∈ lst G (univ \ U) c i) {p q p' q' : V} (hp : p ∈ B') (hq : q ∈ B')
    (hpq : p ≠ q) (he : d p = d q) (hp' : p' ∈ B') (hq' : q' ∈ B')
    (hpq' : p' ≠ q') (he' : d p' = d q') (hne : ¬ ((p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p))) : False := by
  obtain ⟨d', h1, h2, h3⟩ := hG.l22e hC hu h2 hB hd hl
  obtain ⟨-, -, -, r4⟩ := hG.l22 hC hu hc h1 h2 (hB hp) (hB hq) hpq (by rw [h3 p hp, h3 q hq, he])
  exact hne (r4 p' (hB hp') q' (hB hq') hpq' (by rw [h3 p' hp', h3 q' hq', he']))

/-- Lemma 2.3. -/
lemma Host.l23 (hG : Host G) {N Z : Finset V} (h9 : N.card = 9) (hZ : Z.card ≤ 6)
    (hn : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ¬ G.Adj a b → a ∈ Z)
    (h2 : ∀ a ∈ N, (N.filter fun b => b ≠ a ∧ ¬ G.Adj a b).card ≤ 2) : False := by
  set C := N \ Z with hC
  have hCN : C ⊆ N := sdiff_subset
  have hCc : 3 ≤ C.card := by
    have h1 : N ⊆ C ∪ Z := by
      intro x hx
      by_cases h : x ∈ Z
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
    have := card_le_card h1
    have := card_union_le C Z
    omega
  have hu : ∀ u ∈ C, ∀ v ∈ N, v ≠ u → G.Adj u v := by
    intro u hu' v hv hne
    by_contra h
    exact (mem_sdiff.mp hu').2 (hn u (hCN hu') v hv hne.symm h)
  have hNC : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ¬ G.Adj a b → a ∈ N \ C := by
    intro a ha b hb hab h
    refine mem_sdiff.mpr ⟨ha, fun h' => ?_⟩
    exact (mem_sdiff.mp h').2 (hn a ha b hb hab h)
  have hEpos : 0 < (univ \ (univ \ N)).card := by
    rw [sdiff_sdiff_right_self]
    obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < N.card)
    exact card_pos.mpr ⟨p, by simpa using hp⟩
  obtain ⟨c, hc⟩ := hG.col (univ \ N) hEpos
  have hsix : ∀ v ∈ N, 6 ≤ (nb G N v).card := by
    intro v hv
    have h1 : N ⊆ insert v (nb G N v ∪ N.filter fun b => b ≠ v ∧ ¬ G.Adj v b) := by
      intro x hx
      simp only [mem_insert, mem_union, mem_nb, mem_filter]
      tauto
    have h3 := card_le_card h1
    have h4 := card_insert_le v (nb G N v ∪ N.filter fun b => b ≠ v ∧ ¬ G.Adj v b)
    have h5 := card_union_le (nb G N v) (N.filter fun b => b ≠ v ∧ ¬ G.Adj v b)
    have := h2 v hv
    omega
  have s5 : ∀ v ∈ N, 5 ≤ (lst G (univ \ N) c v).card := by
    intro v hv
    have h1 := hG.lst_ge N c v
    have := hsix v hv
    omega
  -- two disjoint nonedges
  have hdis : ∀ p ∈ N, ∀ q ∈ N, ∀ p' ∈ N, ∀ q' ∈ N, p ≠ q → p' ≠ q' → ¬ G.Adj p q → ¬ G.Adj p' q' →
      p ≠ p' → p ≠ q' → q ≠ p' → q ≠ q' → False := by
    intro p hp q hq p' hp' q' hq' h1 h1' h3 h3' e1 e2 e3 e4
    obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (two_common (s5 p hp) (s5 q hq)))
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ lst G (univ \ N) c p' ∩ lst G (univ \ N) c q', b ≠ a :=
      exists_mem_ne (lt_of_lt_of_le (by norm_num) (two_common (s5 p' hp') (s5 q' hq'))) a
    rw [mem_inter] at ha hb
    refine hG.l22two hCN hu (by omega) hc (B' := {p, q, p', q'})
      (d := fun v => if v = p ∨ v = q then a else b) ?_ ?_ ?_ (p := p) (q := q) (p' := p') (q' := q')
      (by simp) (by simp) h1 (by simp) (by simp) (by simp) h1' ?_ ?_
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hNC _ hp _ hq h1 h3
      · exact hNC _ hq _ hp h1.symm (fun h => h3 h.symm)
      · exact hNC _ hp' _ hq' h1' h3'
      · exact hNC _ hq' _ hp' h1'.symm (fun h => h3' h.symm)
    · intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      by_cases h4 : x = p ∨ x = q
      · by_cases h5 : y = p ∨ y = q
        · exfalso
          rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rw [h4, h5] at hxy
          · exact hxy.ne rfl
          · exact h3 hxy
          · exact h3 hxy.symm
          · exact hxy.ne rfl
        · simp only [if_pos h4, if_neg h5]; exact hba.symm
      · by_cases h5 : y = p ∨ y = q
        · simp only [if_neg h4, if_pos h5]; exact hba
        · exfalso
          have h4' : x = p' ∨ x = q' := by tauto
          have h5' : y = p' ∨ y = q' := by tauto
          rcases h4' with h4 | h4 <;> rcases h5' with h5 | h5 <;> rw [h4, h5] at hxy
          · exact hxy.ne rfl
          · exact h3' hxy
          · exact h3' hxy.symm
          · exact hxy.ne rfl
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h | h | h | h
      · simp only [h, true_or, if_true]; exact ha.1
      · simp only [h, or_true, if_true]; exact ha.2
      · have : ¬ (x = p ∨ x = q) := by rw [h]; rintro (h | h); exacts [e1 h.symm, e3 h.symm]
        simp only [if_neg this]; rw [h]; exact hb.1
      · have : ¬ (x = p ∨ x = q) := by rw [h]; rintro (h | h); exacts [e2 h.symm, e4 h.symm]
        simp only [if_neg this]; rw [h]; exact hb.2
    · rw [if_neg, if_neg]
      · rintro (h | h); exacts [e2 h.symm, e4 h.symm]
      · rintro (h | h); exacts [e1 h.symm, e3 h.symm]
    · rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [e1 h.symm, e3 h.symm]
  -- a two-edge path
  have hpath : ∀ o ∈ N, ∀ p ∈ N, ∀ q ∈ N, o ≠ p → o ≠ q → p ≠ q → ¬ G.Adj o p → ¬ G.Adj o q →
      G.Adj p q → False := by
    intro o ho p hp q hq h1 h1' h3 h4 h5 h6
    have hF : Clq G (N.erase o) := by
      intro a ha b hb hab
      rw [mem_erase] at ha hb
      by_contra h
      by_cases a1 : a = p
      · by_cases b1 : b = q
        · exact h (a1 ▸ b1 ▸ h6)
        · exact hdis o ho q hq a ha.2 b hb.2 h1' hab h5 h ha.1.symm hb.1.symm
            (by rw [a1]; exact h3.symm) (Ne.symm b1)
      · by_cases b1 : b = p
        · by_cases a2 : a = q
          · exact h (a2 ▸ b1 ▸ h6.symm)
          · exact hdis o ho q hq a ha.2 b hb.2 h1' hab h5 h ha.1.symm hb.1.symm (Ne.symm a2)
              (by rw [b1]; exact h3.symm)
        · exact hdis o ho p hp a ha.2 b hb.2 h1 hab h4 h ha.1.symm hb.1.symm (Ne.symm a1) (Ne.symm b1)
    have hc8 : (N.erase o).card = 8 := by rw [card_erase_of_mem ho, h9]
    have h7 : nb G (N.erase o) o = nb G N o := by
      ext x; simp only [mem_nb, mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne', h.1⟩, h.2⟩⟩
    have h8 := hsix o ho
    have h9' : 2 ≤ (N.erase o \ nb G (N.erase o) o).card := by
      have : ({p, q} : Finset V) ⊆ N.erase o \ nb G (N.erase o) o := by
        intro x hx
        rcases eq_or_of_mem_pair hx with h | h <;> rw [h, mem_sdiff, mem_erase, mem_nb]
        · exact ⟨⟨h1.symm, hp⟩, fun h => h4 h.2⟩
        · exact ⟨⟨h1'.symm, hq⟩, fun h => h5 h.2⟩
      have := card_le_card this
      rwa [card_pair h3] at this
    have := hG.l21c hF (notMem_erase o N) (by rw [h7]; omega) h9'
    rw [h7] at this
    omega
  -- a nonedge
  obtain ⟨p, hp, q, hq, hpq, hadj⟩ : ∃ p ∈ N, ∃ q ∈ N, p ≠ q ∧ ¬ G.Adj p q := by
    by_contra h
    push Not at h
    exact hG.no9 (S := N) (fun a ha b hb hab => h a ha b hb hab) (by omega)
  by_cases htri : ∃ r ∈ N, r ≠ p ∧ r ≠ q ∧ (¬ G.Adj p r ∨ ¬ G.Adj q r)
  · -- a triangle in the complement
    obtain ⟨r, hr, hrp, hrq, hor⟩ := htri
    have h3 : ¬ G.Adj p r := by
      by_contra h
      exact hpath q hq p hp r hr hpq.symm hrq.symm hrp.symm (fun h => hadj h.symm)
        (hor.resolve_left (not_not.mpr h)) h
    have h4 : ¬ G.Adj q r := by
      intro h
      exact hpath p hp q hq r hr hpq hrp.symm hrq.symm hadj h3 h
    have hB : ({p, q, r} : Finset V) ⊆ N \ C := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hNC _ hp _ hq hpq hadj
      · exact hNC _ hq _ hp hpq.symm (fun h => hadj h.symm)
      · exact hNC _ hr _ hp hrp (fun h => h3 h.symm)
    have hind : ∀ x ∈ ({p, q, r} : Finset V), ∀ y ∈ ({p, q, r} : Finset V), ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with h5 | h5 | h5 <;> rcases hy with h6 | h6 | h6 <;> rw [h5, h6] at hxy
      · exact hxy.ne rfl
      · exact hadj hxy
      · exact h3 hxy
      · exact hadj hxy.symm
      · exact hxy.ne rfl
      · exact h4 hxy
      · exact h3 hxy.symm
      · exact h4 hxy.symm
      · exact hxy.ne rfl
    obtain ⟨u, hu'⟩ := card_pos.mp (by omega : 0 < C.card)
    -- every list of a tip is contained in the list of `u`
    have hsub : ∀ x y z, x ∈ ({p, q, r} : Finset V) → y ∈ ({p, q, r} : Finset V) →
        z ∈ ({p, q, r} : Finset V) → x ≠ y → x ≠ z → y ≠ z →
        lst G (univ \ N) c x ⊆ lst G (univ \ N) c u ∧ (lst G (univ \ N) c u).card = 7 := by
      intro x y z hx hy hz hxy hxz hyz
      have k : ∀ t ∈ ({p, q, r} : Finset V), t ∈ N := fun t ht => (mem_sdiff.mp (hB ht)).1
      obtain ⟨b, hb⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num)
        (two_common (s5 y (k y hy)) (s5 z (k z hz))))
      rw [mem_inter] at hb
      have hT : ({x, y, z} : Finset V) ⊆ {p, q, r} := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have main : ∀ a ∈ lst G (univ \ N) c x, (lst G (univ \ N) c u).card + 2 = N.card ∧
          a ∈ lst G (univ \ N) c u := by
        intro a ha
        have := hG.l22one hCN hu (by omega) hc (B' := {x, y, z}) (hT.trans hB)
          (d := fun v => if v = x then a else b)
          (fun s hs t ht hst => absurd hst (hind s (hT hs) t (hT ht))) (by
            intro i hi
            simp only [mem_insert, mem_singleton] at hi
            rcases hi with h | h | h
            · simp only [h, if_true]; exact ha
            · simp only [h, if_neg hxy.symm]; exact hb.1
            · simp only [h, if_neg hxz.symm]; exact hb.2) (p := y) (q := z) (by simp) (by simp) hyz
          (by simp only [if_neg hxy.symm, if_neg hxz.symm])
        refine ⟨this.1 u hu', ?_⟩
        have := this.2.2 u hu' x (by simp)
        simpa using this
      obtain ⟨a, ha⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (s5 x (k x hx)))
      refine ⟨fun a ha => (main a ha).2, ?_⟩
      have := (main a ha).1
      omega
    have k1 := hsub p q r (by simp) (by simp) (by simp) hpq hrp.symm hrq.symm
    have k2 := hsub q p r (by simp) (by simp) (by simp) hpq.symm hrq.symm hrp.symm
    have k3 := hsub r p q (by simp) (by simp) (by simp) hrp hrq hpq
    obtain ⟨a, ha⟩ : ((lst G (univ \ N) c p ∩ lst G (univ \ N) c q) ∩ lst G (univ \ N) c r).Nonempty := by
      rw [← card_pos]
      have a1 := card_union_add_card_inter (lst G (univ \ N) c p) (lst G (univ \ N) c q)
      have a2 := card_union_add_card_inter (lst G (univ \ N) c p ∩ lst G (univ \ N) c q)
        (lst G (univ \ N) c r)
      have a3 := card_le_card (union_subset k1.1 k2.1)
      have a4 := card_le_card (union_subset (inter_subset_left.trans k1.1) k3.1 :
        lst G (univ \ N) c p ∩ lst G (univ \ N) c q ∪ lst G (univ \ N) c r ⊆ _)
      have := s5 p hp
      have := s5 q hq
      have := s5 r hr
      omega
    rw [mem_inter, mem_inter] at ha
    refine hG.l22two hCN hu (by omega) hc (B' := {p, q, r}) hB (d := fun _ => a)
      (fun s hs t ht hst => absurd hst (hind s hs t ht)) ?_ (p := p) (q := q) (p' := p) (q' := r)
      (by simp) (by simp) hpq rfl (by simp) (by simp) hrp.symm rfl ?_
    · intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with h | h | h <;> rw [h]
      · exact ha.1.1
      · exact ha.1.2
      · exact ha.2
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact hrq h
      · exact hpq h
  · -- a single nonedge
    push Not at htri
    have hall : ∀ x ∈ N, x ≠ p → x ≠ q → ∀ y ∈ N, y ≠ x → G.Adj x y := by
      intro x hx h1 h3 y hy hyx
      by_contra h
      by_cases a1 : y = p
      · exact h (a1 ▸ (htri x hx h1 h3).1.symm)
      · by_cases a2 : y = q
        · exact h (a2 ▸ (htri x hx h1 h3).2.symm)
        · exact hdis p hp q hq x hx y hy hpq hyx.symm hadj h (Ne.symm h1) (Ne.symm a1)
            (Ne.symm h3) (Ne.symm a2)
    refine hG.l23s (N := N) (C := (N.erase p).erase q) (p := p) (q := q) h9
      ((erase_subset _ _).trans (erase_subset _ _)) ?_ ?_ ?_ ?_ hpq hadj ?_
    · rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩), card_erase_of_mem hp, h9]
    · intro u hu' v hv hne
      rw [mem_erase, mem_erase] at hu'
      exact hall u hu'.2.2 hu'.2.1 hu'.1 v hv hne
    · simp [hp]
    · simp [hq]
    · intro x hx
      rw [mem_sdiff, mem_erase, mem_erase] at hx
      by_contra h
      rw [not_or] at h
      exact hx.2 ⟨h.2, h.1, hx.1⟩

/-- The consequence of Lemma 2.3. -/
lemma Host.addK2 (hG : Host G) (R : Finset V) (hR : 0 < (univ \ R).card)
    (K : V → V → Prop) [DecidableRel K] (hKs : ∀ a b, K a b → K b a) (hKi : ∀ a, ¬ K a a)
    (Z : Finset V) (hZ : Z.card ≤ 6) (hKZ : ∀ a b, K a b → a ∈ Z)
    (hK2 : ∀ a ∈ R, (R.filter (K a)).card ≤ 2)
    (hd : ∀ v ∈ R, (R.filter fun u => G.Adj v u ∨ K v u).card ≤ 9) :
    ∃ c : V → Fin 8, PC G R c ∧ ∀ a ∈ R, ∀ b ∈ R, K a b → c a ≠ c b := by
  refine hG.addE R hR K hKs hKi hd ?_
  intro S hS hSK
  by_contra h
  push Not at h
  obtain ⟨N, hN, hNc⟩ := exists_subset_card_eq (show 9 ≤ S.card by omega)
  refine hG.l23 hNc hZ ?_ ?_
  · intro a ha b hb hab hadj
    exact hKZ a b ((hSK a (hN ha) b (hN hb) hab).resolve_left hadj)
  · intro a ha
    refine le_trans (card_le_card ?_) (hK2 a (hS (hN ha)))
    intro b hb
    rw [mem_filter] at hb ⊢
    exact ⟨hS (hN hb.1), (hSK a (hN ha) b (hN hb.1) hb.2.1.symm).resolve_left hb.2.2⟩

end BK

/- From B4.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A star of new edges with centre `z` and leaves `P`. -/
def st (z : V) (P : Finset V) : V → V → Prop := fun a x => (a = z ∧ x ∈ P) ∨ (x = z ∧ a ∈ P)

instance (z : V) (P : Finset V) : DecidableRel (st z P) := fun a b => by unfold st; infer_instance

lemma st_symm (z : V) (P : Finset V) : ∀ a b, st z P a b → st z P b a := by unfold st; tauto

lemma st_irrefl {z : V} {P : Finset V} (h : z ∉ P) : ∀ a, ¬ st z P a a := by
  rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact h (h1 ▸ h2)

lemma st_center {z : V} {P : Finset V} (h : z ∉ P) {x : V} : st z P z x ↔ x ∈ P := by
  constructor
  · rintro (⟨-, h2⟩ | ⟨-, h2⟩)
    · exact h2
    · exact absurd h2 h
  · exact fun hx => Or.inl ⟨rfl, hx⟩

lemma st_leaf {z : V} {P : Finset V} {a x : V} (ha : a ≠ z) : st z P a x ↔ x = z ∧ a ∈ P := by
  constructor
  · rintro (⟨h1, -⟩ | h2)
    · exact absurd h1 ha
    · exact h2
  · exact fun h => Or.inr h

lemma filter_pair_card {R : Finset V} {p : V → Prop} [DecidablePred p] {a b : V}
    (h : ∀ x ∈ R, p x → x = a ∨ x = b) : (R.filter p).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (card_le_two (a := a) (b := b))
  intro x hx
  rw [mem_filter] at hx
  simpa using h x hx.1 hx.2

/-- Lemma 2.4. -/
lemma Host.l24 (hG : Host G) {F : Finset V} (hF : Clq G F) (h8 : F.card = 8) {z : V} (hz : z ∉ F) :
    (nb G F z).card ≤ 1 := by
  by_contra hcon
  obtain ⟨z, hz', hmax⟩ := exists_max_image (univ \ F) (fun z => (nb G F z).card)
    ⟨z, mem_sdiff.mpr ⟨mem_univ _, hz⟩⟩
  have hU2 : 2 ≤ (nb G F z).card := by
    have := hmax _ (mem_sdiff.mpr ⟨mem_univ _, hz⟩); omega
  clear hcon hz
  have hz := (mem_sdiff.mp hz').2
  set U := nb G F z with hU
  have hUF : U ⊆ F := nb_sub F z
  have hUV := card_sdiff_add_card_eq_card hUF
  have hU3 : U.card ≤ 3 := by
    by_contra h
    by_cases h2 : 2 ≤ (F \ U).card
    · have h' : U.card = 3 := hG.l21c hF hz (show 3 ≤ U.card by omega) h2
      omega
    · refine hG.l23 (N := insert z F) (Z := insert z (F \ U)) ?_ ?_ ?_ ?_
      · rw [card_insert_of_notMem hz, h8]
      · have := card_insert_le z (F \ U); omega
      · intro a ha b hb hab hadj
        rcases mem_insert.mp ha with h1 | h1
        · rw [h1]; exact mem_insert_self _ _
        · rcases mem_insert.mp hb with h3 | h3
          · refine mem_insert_of_mem (mem_sdiff.mpr ⟨h1, fun h' => hadj ?_⟩)
            rw [h3]; exact (mem_nb.mp h').2.symm
          · exact absurd (hF a h1 b h3 hab) hadj
      · intro a ha
        rcases mem_insert.mp ha with h1 | h1
        · refine le_trans (card_le_card ?_) (show (F \ U).card ≤ 2 by omega)
          intro x hx
          rw [mem_filter, mem_insert] at hx
          have h3 := hx.1.resolve_left (h1 ▸ hx.2.1)
          exact mem_sdiff.mpr ⟨h3, fun h' => hx.2.2 (h1 ▸ (mem_nb.mp h').2)⟩
        · refine filter_pair_card (a := z) (b := z) ?_
          intro x hx hx'
          rcases mem_insert.mp hx with h3 | h3
          · exact Or.inl h3
          · exact absurd (hF a h1 x h3 hx'.1.symm) hx'.2
  set H := univ \ F with hH
  have hHpos : 0 < (univ \ H).card := by
    rw [hH, sdiff_sdiff_right_self]
    exact card_pos.mpr ((card_pos.mp (by omega : 0 < F.card)).mono (by simp))
  have hzH : z ∈ H := hz'
  have hP : ∀ b ∈ F, (nb G H b).card ≤ 2 := by
    intro b hb
    have h1 := hG.deg b
    rw [nb_univ_split F b, nb_clq_card hF hb, h8] at h1
    change (nb G (univ \ F) b).card ≤ 2
    omega
  have hzP : ∀ b ∈ F, b ∉ U → z ∉ nb G H b := by
    intro b hb hbU h
    exact hbU (mem_nb.mpr ⟨hb, (mem_nb.mp h).2.symm⟩)
  set W := insert z F with hW
  have hUW : U ⊆ W := hUF.trans (subset_insert _ _)
  have hEH : univ \ W ⊆ H := by
    intro x hx
    rw [hW, mem_sdiff, mem_insert, not_or] at hx
    exact mem_sdiff.mpr ⟨mem_univ _, hx.2.2⟩
  have hu : ∀ u ∈ U, ∀ v ∈ W, v ≠ u → G.Adj u v := by
    intro u hu' v hv hne
    rcases mem_insert.mp hv with h | h
    · rw [h]; exact (mem_nb.mp hu').2.symm
    · exact hF u (hUF hu') v h hne.symm
  have hWc : W.card = 9 := by rw [hW, card_insert_of_notMem hz, h8]
  have hNW : ∀ u ∈ U, (nb G W u).card = 8 := by
    intro u hu'
    have : nb G W u = W.erase u := by
      ext x
      rw [mem_nb, mem_erase]
      exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun h => ⟨h.2, hu u hu' x h.2 h.1⟩⟩
    rw [this, card_erase_of_mem (hUW hu'), hWc]
  -- the effect of a separating colouring
  have S2 : ∀ {c : V → Fin 8}, PC G H c → ∀ b ∈ F, b ∉ U → (∀ x ∈ nb G H b, c x ≠ c z) →
      (∀ u ∈ U, (lst G (univ \ W) c u).card + 2 = W.card) ∧
      (∀ u ∈ U, ∀ u' ∈ U, lst G (univ \ W) c u = lst G (univ \ W) c u') ∧
      ∀ u ∈ U, c z ∈ lst G (univ \ W) c u := by
    intro c hc b hb hbU hsep
    have hbz : b ≠ z := by rintro rfl; exact hz hb
    have hzb : ¬ G.Adj z b := fun h => hbU (mem_nb.mpr ⟨hb, h⟩)
    have hzU : z ∉ U := fun h => hz (hUF h)
    have r := hG.l22one hUW hu hU2 (hc.sub hEH) (B' := {z, b}) (d := fun _ => c z) (by
        intro x hx
        rcases eq_or_of_mem_pair hx with h | h <;> rw [h]
        · exact mem_sdiff.mpr ⟨mem_insert_self _ _, hzU⟩
        · exact mem_sdiff.mpr ⟨mem_insert_of_mem hb, hbU⟩) (by
        intro x hx y hy hxy
        exfalso
        rcases eq_or_of_mem_pair hx with h | h <;> rcases eq_or_of_mem_pair hy with h' | h' <;>
          rw [h, h'] at hxy
        · exact hxy.ne rfl
        · exact hzb hxy
        · exact hzb hxy.symm
        · exact hxy.ne rfl) (by
        intro x hx
        rcases eq_or_of_mem_pair hx with h | h <;> rw [h]
        · refine mem_lst.mpr fun u hu' hadj => ?_
          exact (hc z hzH u (hEH hu') hadj).symm
        · refine mem_lst.mpr fun u hu' hadj => ?_
          exact hsep u (mem_nb.mpr ⟨hEH hu', hadj⟩)) (p := z) (q := b) (by simp) (by simp) hbz.symm rfl
    exact ⟨r.1, r.2.1, fun u hu' => r.2.2 u hu' z (by simp)⟩
  have hx1 : ∀ {c : V → Fin 8}, PC G H c → ∀ b ∈ F, b ∉ U → (∀ x ∈ nb G H b, c x ≠ c z) →
      ∀ u ∈ U, (nb G (univ \ W) u).card = 1 ∧ ∀ u' ∈ U, ∀ x ∈ nb G (univ \ W) u,
        ∀ x' ∈ nb G (univ \ W) u', c x = c x' := by
    intro c hc b hb hbU hsep
    obtain ⟨r1, r2, -⟩ := S2 hc b hb hbU hsep
    have h1 : ∀ u ∈ U, (nb G (univ \ W) u).card = 1 := by
      intro u hu'
      have a1 := r1 u hu'
      have a2 := hNW u hu'
      have := (hG.tight (W := W) (c := c) (i := u) (by omega)).1
      omega
    intro u hu'
    refine ⟨h1 u hu', ?_⟩
    intro u' hu'' x hx x' hx'
    have a1 : c x ∉ lst G (univ \ W) c u := by
      intro h
      rw [mem_nb] at hx
      exact mem_lst.mp h x hx.1 hx.2 rfl
    rw [r2 u hu' u' hu''] at a1
    obtain ⟨y, hy⟩ := card_eq_one.mp (h1 u' hu'')
    rw [hy, mem_singleton] at hx'
    rw [lst, hy, image_singleton, mem_sdiff, not_and, not_not, mem_singleton] at a1
    rw [hx']; exact a1 (mem_univ _)
  -- a vertex off `U`
  obtain ⟨b, hbV, b', hbV', hbb⟩ := one_lt_card.mp (show 1 < (F \ U).card by omega)
  rw [mem_sdiff] at hbV hbV'
  obtain ⟨hb, hbU⟩ := hbV
  obtain ⟨hb', hbU'⟩ := hbV'
  have hFH : ∀ x ∈ F, x ∉ H := fun x hx h => (mem_sdiff.mp h).2 hx
  have hstar1 : ∀ v ∈ H, (H.filter (st z (nb G H b) v)).card ≤ 2 := by
    intro v _
    by_cases h1 : v = z
    · refine le_trans (card_le_card ?_) (hP b hb)
      intro x hx
      rw [mem_filter, h1, st_center (hzP b hb hbU)] at hx
      exact hx.2
    · refine filter_pair_card (a := z) (b := z) ?_
      intro x _ hx
      rw [st_leaf h1] at hx
      exact Or.inl hx.1
  -- the common exterior neighbour
  obtain ⟨u0, hu0⟩ := card_pos.mp (by omega : 0 < U.card)
  have hone : ∀ u ∈ U, (nb G (univ \ W) u).card = 1 := by
    obtain ⟨c, hc, hcK⟩ := hG.addK2 H hHpos (st z (nb G H b)) (st_symm _ _)
      (st_irrefl (hzP b hb hbU)) (insert z (nb G H b))
      (by have := card_insert_le z (nb G H b); have := hP b hb; omega)
      (by
        rintro x y (⟨h1, -⟩ | ⟨-, h1⟩)
        · rw [h1]; exact mem_insert_self _ _
        · exact mem_insert_of_mem h1) hstar1 (by
        intro v hv
        by_cases h1 : v = z
        · refine hG.pay (nb G H b) U ?_ ?_ ((hP b hb).trans hU2)
          · intro u _ h
            rwa [h1, st_center (hzP b hb hbU)] at h
          · intro u hu'
            exact ⟨hFH u (hUF hu'), h1 ▸ (mem_nb.mp hu').2⟩
        · by_cases h2 : v ∈ nb G H b
          · refine hG.pay {z} {b} ?_ ?_ (by simp)
            · intro u _ h
              rw [st_leaf h1] at h
              exact mem_singleton.mpr h.1
            · intro u hu'
              rw [mem_singleton.mp hu']
              exact ⟨hFH b hb, (mem_nb.mp h2).2.symm⟩
          · refine hG.pay ∅ ∅ ?_ (by simp) (by simp)
            intro u _ h
            rw [st_leaf h1] at h
            exact absurd h.2 h2)
    intro u hu'
    refine (hx1 hc b hb hbU ?_ u hu').1
    intro x hx
    exact (hcK z hzH x (nb_sub _ _ hx) (Or.inl ⟨rfl, hx⟩)).symm
  obtain ⟨x, hx⟩ := card_eq_one.mp (hone u0 hu0)
  have hxall : ∀ u ∈ U, nb G (univ \ W) u = {x} := by
    intro u hu'
    obtain ⟨y, hy⟩ := card_eq_one.mp (hone u hu')
    by_contra hne
    have hyx : x ≠ y := by rintro rfl; exact hne hy
    have hxm : x ∈ nb G (univ \ W) u0 := by rw [hx]; simp
    have hym : y ∈ nb G (univ \ W) u := by rw [hy]; simp
    rw [mem_nb] at hxm hym
    have hxz : x ≠ z := by
      rintro rfl; exact (mem_sdiff.mp hxm.1).2 (mem_insert_self _ _)
    have hyz : y ≠ z := by
      rintro rfl; exact (mem_sdiff.mp hym.1).2 (mem_insert_self _ _)
    have hu0b : u0 ≠ b := by rintro rfl; exact hbU hu0
    have hub : u ≠ b := by rintro rfl; exact hbU hu'
    have hP2 := hP b hb
    obtain ⟨c, hc, hcK⟩ := hG.addK2 H hHpos (fun a w => st z (nb G H b) a w ∨ pr x y a w)
      (fun a w h => h.imp (st_symm _ _ _ _) (pr_symm _ _ _ _))
      (fun a h => h.elim (st_irrefl (hzP b hb hbU) a) (pr_irrefl hyx a))
      (insert z (insert x (insert y (nb G H b))))
      (by
        have a1 := card_insert_le z (insert x (insert y (nb G H b)))
        have a2 := card_insert_le x (insert y (nb G H b))
        have a3 := card_insert_le y (nb G H b)
        omega)
      (by
        rintro v w ((⟨h1, -⟩ | ⟨-, h1⟩) | (⟨h1, -⟩ | ⟨h1, -⟩))
        · rw [h1]; simp
        · simp only [mem_insert]; tauto
        · rw [h1]; simp
        · rw [h1]; simp) (by
        intro v _
        by_cases h1 : v = z
        · refine le_trans (card_le_card ?_) (hP b hb)
          intro w hw
          rw [mem_filter, h1, st_center (hzP b hb hbU)] at hw
          rcases hw.2 with h | (⟨h, -⟩ | ⟨h, -⟩)
          · exact h
          · exact absurd h.symm hxz
          · exact absurd h.symm hyz
        · by_cases h2 : v = x
          · refine filter_pair_card (a := z) (b := y) ?_
            rintro w - (h | (⟨-, h⟩ | ⟨h, -⟩))
            · rw [st_leaf h1] at h; exact Or.inl h.1
            · exact Or.inr h
            · exact absurd (h2.symm.trans h) hyx
          · refine filter_pair_card (a := z) (b := x) ?_
            rintro w - (h | (⟨h, -⟩ | ⟨-, h⟩))
            · rw [st_leaf h1] at h; exact Or.inl h.1
            · exact absurd h h2
            · exact Or.inr h) (by
        intro v hv
        by_cases h1 : v = z
        · refine hG.pay (K := fun a w => st z (nb G H b) a w ∨ pr x y a w) (nb G H b) U ?_ ?_
            ((hP b hb).trans hU2)
          · rintro w - (h | (⟨h, -⟩ | ⟨h, -⟩))
            · rwa [h1, st_center (hzP b hb hbU)] at h
            · exact absurd (h.symm.trans h1) hxz
            · exact absurd (h.symm.trans h1) hyz
          · intro w hw
            exact ⟨hFH w (hUF hw), h1 ▸ (mem_nb.mp hw).2⟩
        · -- the new neighbours of `v ≠ z`
          have gen : ∀ (o w0 : V), v = o → G.Adj w0 o → w0 ∈ F → w0 ≠ b → ∀ o' : V,
              (∀ w, pr x y v w → w = o') →
              (H.filter fun w => G.Adj v w ∨ (st z (nb G H b) v w ∨ pr x y v w)).card ≤ 9 := by
            intro o w0 ho hadj hw0 hw0b o' hpr
            by_cases h2 : v ∈ nb G H b
            · refine hG.pay (K := fun a w => st z (nb G H b) a w ∨ pr x y a w) {z, o'} {b, w0} ?_ ?_ ?_
              · rintro w - (h | h)
                · rw [st_leaf h1] at h; rw [h.1]; simp
                · rw [hpr w h]; simp
              · intro w hw
                rcases eq_or_of_mem_pair hw with h | h <;> rw [h]
                · exact ⟨hFH b hb, (mem_nb.mp h2).2.symm⟩
                · exact ⟨hFH w0 hw0, ho ▸ hadj.symm⟩
              · rw [card_pair hw0b.symm]; exact card_le_two
            · refine hG.pay (K := fun a w => st z (nb G H b) a w ∨ pr x y a w) {o'} {w0} ?_ ?_ (by simp)
              · rintro w - (h | h)
                · rw [st_leaf h1] at h; exact absurd h.2 h2
                · rw [hpr w h]; simp
              · intro w hw
                rw [mem_singleton.mp hw]
                exact ⟨hFH w0 hw0, ho ▸ hadj.symm⟩
          by_cases h2 : v = x
          · refine gen x u0 h2 hxm.2 (hUF hu0) hu0b y ?_
            rintro w (⟨-, h⟩ | ⟨h, -⟩)
            · exact h
            · exact absurd (h2.symm.trans h) hyx
          · by_cases h3 : v = y
            · refine gen y u h3 hym.2 (hUF hu') hub x ?_
              rintro w (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h h2
              · exact h
            · by_cases h4 : v ∈ nb G H b
              · refine hG.pay (K := fun a w => st z (nb G H b) a w ∨ pr x y a w) {z} {b} ?_ ?_ (by simp)
                · rintro w - (h | (⟨h, -⟩ | ⟨h, -⟩))
                  · rw [st_leaf h1] at h; exact mem_singleton.mpr h.1
                  · exact absurd h h2
                  · exact absurd h h3
                · intro w hw
                  rw [mem_singleton.mp hw]
                  exact ⟨hFH b hb, (mem_nb.mp h4).2.symm⟩
              · refine hG.pay (K := fun a w => st z (nb G H b) a w ∨ pr x y a w) ∅ ∅ ?_ (by simp) (by simp)
                rintro w - (h | (⟨h, -⟩ | ⟨h, -⟩))
                · rw [st_leaf h1] at h; exact absurd h.2 h4
                · exact absurd h h2
                · exact absurd h h3)
    have h3 := (hx1 hc b hb hbU (by
      intro w hw
      exact (hcK z hzH w (nb_sub _ _ hw) (Or.inl (Or.inl ⟨rfl, hw⟩))).symm) u0 hu0).2 u hu' x
        (mem_nb.mpr hxm) y (mem_nb.mpr hym)
    exact hcK x (hEH hxm.1) y (hEH hym.1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) h3
  -- `x` misses `F - U`
  have hxU : ∀ u ∈ U, x ∈ univ \ W ∧ G.Adj u x := by
    intro u hu'
    have : x ∈ nb G (univ \ W) u := by rw [hxall u hu']; simp
    exact mem_nb.mp this
  have hxH := hEH (hxU u0 hu0).1
  have hxz : x ≠ z := by
    rintro rfl; exact (mem_sdiff.mp (hxU u0 hu0).1).2 (mem_insert_self _ _)
  have hnx : nb G F x = U := by
    symm
    refine eq_of_subset_of_card_le ?_ (hmax x hxH)
    intro u hu'
    exact mem_nb.mpr ⟨hUF hu', (hxU u hu').2.symm⟩
  have hxP : ∀ b ∈ F, b ∉ U → x ∉ nb G H b := by
    intro b hb hbU h
    exact hbU (hnx ▸ mem_nb.mpr ⟨hb, (mem_nb.mp h).2.symm⟩)
  have hP2 := hP b hb
  have hP2' := hP b' hb'
  let K : V → V → Prop := fun a w => st z (nb G H b) a w ∨ st x (nb G H b') a w
  have hKz : ∀ w, K z w → w ∈ nb G H b := by
    rintro w (h | h)
    · rwa [st_center (hzP b hb hbU)] at h
    · rw [st_leaf hxz.symm] at h
      exact absurd h.2 (hzP b' hb' hbU')
  have hKx : ∀ w, K x w → w ∈ nb G H b' := by
    rintro w (h | h)
    · rw [st_leaf hxz] at h
      exact absurd h.2 (hxP b hb hbU)
    · rwa [st_center (hxP b' hb' hbU')] at h
  have hKl : ∀ v w, v ≠ z → v ≠ x → K v w → (w = z ∧ v ∈ nb G H b) ∨ (w = x ∧ v ∈ nb G H b') := by
    rintro v w h1 h2 (h | h)
    · rw [st_leaf h1] at h; exact Or.inl h
    · rw [st_leaf h2] at h; exact Or.inr h
  obtain ⟨c, hc, hcK⟩ := hG.addK2 H hHpos K
    (fun a w h => h.imp (st_symm _ _ _ _) (st_symm _ _ _ _))
    (fun a h => h.elim (st_irrefl (hzP b hb hbU) a) (st_irrefl (hxP b' hb' hbU') a))
    (insert z (insert x (nb G H b ∪ nb G H b')))
    (by
      have a1 := card_insert_le z (insert x (nb G H b ∪ nb G H b'))
      have a2 := card_insert_le x (nb G H b ∪ nb G H b')
      have a3 := card_union_le (nb G H b) (nb G H b')
      omega)
    (by
      intro v w h
      simp only [mem_insert, mem_union]
      by_cases h1 : v = z
      · exact Or.inl h1
      · by_cases h2 : v = x
        · exact Or.inr (Or.inl h2)
        · rcases hKl v w h1 h2 h with h | h
          · exact Or.inr (Or.inr (Or.inl h.2))
          · exact Or.inr (Or.inr (Or.inr h.2))) (by
      intro v _
      by_cases h1 : v = z
      · refine le_trans (card_le_card ?_) hP2
        intro w hw
        rw [mem_filter, h1] at hw
        exact hKz w hw.2
      · by_cases h2 : v = x
        · refine le_trans (card_le_card ?_) hP2'
          intro w hw
          rw [mem_filter, h2] at hw
          exact hKx w hw.2
        · refine filter_pair_card (a := z) (b := x) ?_
          intro w _ h
          exact (hKl v w h1 h2 h).imp (fun h => h.1) (fun h => h.1)) (by
      intro v hv
      by_cases h1 : v = z
      · refine hG.pay (K := K) (nb G H b) U ?_ ?_ (hP2.trans hU2)
        · intro w _ h; rw [h1] at h; exact hKz w h
        · intro w hw
          exact ⟨hFH w (hUF hw), h1 ▸ (mem_nb.mp hw).2⟩
      · by_cases h2 : v = x
        · refine hG.pay (K := K) (nb G H b') U ?_ ?_ (hP2'.trans hU2)
          · intro w _ h; rw [h2] at h; exact hKx w h
          · intro w hw
            exact ⟨hFH w (hUF hw), h2 ▸ (hxU w hw).2.symm⟩
        · by_cases h3 : v ∈ nb G H b
          · by_cases h4 : v ∈ nb G H b'
            · refine hG.pay (K := K) {z, x} {b, b'} ?_ ?_ ?_
              · intro w _ h
                rcases hKl v w h1 h2 h with h | h <;> rw [h.1] <;> simp
              · intro w hw
                rcases eq_or_of_mem_pair hw with h | h <;> rw [h]
                · exact ⟨hFH b hb, (mem_nb.mp h3).2.symm⟩
                · exact ⟨hFH b' hb', (mem_nb.mp h4).2.symm⟩
              · rw [card_pair hbb]; exact card_le_two
            · refine hG.pay (K := K) {z} {b} ?_ ?_ (by simp)
              · intro w _ h
                rcases hKl v w h1 h2 h with h | h
                · exact mem_singleton.mpr h.1
                · exact absurd h.2 h4
              · intro w hw
                rw [mem_singleton.mp hw]
                exact ⟨hFH b hb, (mem_nb.mp h3).2.symm⟩
          · by_cases h4 : v ∈ nb G H b'
            · refine hG.pay (K := K) {x} {b'} ?_ ?_ (by simp)
              · intro w _ h
                rcases hKl v w h1 h2 h with h | h
                · exact absurd h.2 h3
                · exact mem_singleton.mpr h.1
              · intro w hw
                rw [mem_singleton.mp hw]
                exact ⟨hFH b' hb', (mem_nb.mp h4).2.symm⟩
            · refine hG.pay (K := K) ∅ ∅ ?_ (by simp) (by simp)
              intro w _ h
              rcases hKl v w h1 h2 h with h | h
              · exact absurd h.2 h3
              · exact absurd h.2 h4)
  have hsepz : ∀ w ∈ nb G H b, c w ≠ c z := fun w hw =>
    (hcK z hzH w (nb_sub _ _ hw) (Or.inl (Or.inl ⟨rfl, hw⟩))).symm
  have hsepx : ∀ w ∈ nb G H b', c w ≠ c x := fun w hw =>
    (hcK x hxH w (nb_sub _ _ hw) (Or.inr (Or.inl ⟨rfl, hw⟩))).symm
  obtain ⟨-, -, t3⟩ := S2 hc b hb hbU hsepz
  have hzx : c x ≠ c z := mem_lst.mp (t3 u0 hu0) x (hxU u0 hu0).1 (hxU u0 hu0).2
  have hbz : b ≠ z := by rintro rfl; exact hz hb
  have hbz' : b' ≠ z := by rintro rfl; exact hz hb'
  have hzU : z ∉ U := fun h => hz (hUF h)
  have r := hG.l22one hUW hu hU2 (hc.sub hEH) (B' := {z, b, b'})
    (d := fun v => if v = b' then c x else c z) (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h <;> rw [h]
      · exact mem_sdiff.mpr ⟨mem_insert_self _ _, hzU⟩
      · exact mem_sdiff.mpr ⟨mem_insert_of_mem hb, hbU⟩
      · exact mem_sdiff.mpr ⟨mem_insert_of_mem hb', hbU'⟩) (by
      intro v hv w hw hvw
      simp only [mem_insert, mem_singleton] at hv hw
      by_cases h1 : v = b'
      · by_cases h2 : w = b'
        · exact absurd (h1.trans h2.symm) hvw.ne
        · simp only [if_pos h1, if_neg h2]; exact hzx
      · by_cases h2 : w = b'
        · simp only [if_neg h1, if_pos h2]; exact hzx.symm
        · exfalso
          have hzb : ¬ G.Adj z b := fun h => hbU (mem_nb.mpr ⟨hb, h⟩)
          rcases hv with h | h | h <;> rcases hw with h' | h' | h' <;> try contradiction
          · rw [h, h'] at hvw; exact hvw.ne rfl
          · rw [h, h'] at hvw; exact hzb hvw
          · rw [h, h'] at hvw; exact hzb hvw.symm
          · rw [h, h'] at hvw; exact hvw.ne rfl) (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h
      · rw [h, if_neg hbz'.symm]
        refine mem_lst.mpr fun u hu' hadj => ?_
        exact (hc z hzH u (hEH hu') hadj).symm
      · rw [h, if_neg hbb]
        refine mem_lst.mpr fun u hu' hadj => ?_
        exact hsepz u (mem_nb.mpr ⟨hEH hu', hadj⟩)
      · rw [h, if_pos rfl]
        refine mem_lst.mpr fun u hu' hadj => ?_
        exact hsepx u (mem_nb.mpr ⟨hEH hu', hadj⟩)) (p := z) (q := b) (by simp) (by simp) hbz.symm
      (by simp only [if_neg hbz'.symm, if_neg hbb])
  have := r.2.2 u0 hu0 b' (by simp)
  simp only [if_true] at this
  exact mem_lst.mp this x (hxU u0 hu0).1 (hxU u0 hu0).2 rfl

end BK

/- From B5.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Host.pay' (hG : Host G) {R : Finset V} {K : V → V → Prop} [DecidableRel K] {v : V} {m : ℕ}
    (A B : Finset V) (hA : ∀ u ∈ R, K v u → u ∈ A) (hB : ∀ u ∈ B, u ∉ R ∧ G.Adj v u)
    (h : A.card + m ≤ B.card) : (R.filter fun u => G.Adj v u ∨ K v u).card + m ≤ 9 := by
  have h1 : (R.filter fun u => G.Adj v u ∨ K v u) ⊆ nb G R v ∪ A := by
    intro x hx
    rw [mem_filter] at hx
    rcases hx.2 with h | h
    · exact mem_union_left _ (mem_nb.mpr ⟨hx.1, h⟩)
    · exact mem_union_right _ (hA x hx.1 h)
  have h2 := hG.deg v
  rw [nb_univ_split R v] at h2
  have h3 : B ⊆ nb G (univ \ R) v := by
    intro x hx
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (hB x hx).1⟩, (hB x hx).2⟩
  have h4 := card_le_card h1
  have h5 := card_union_le (nb G R v) A
  have h6 := card_le_card h3
  omega

/-- A star with at most two leaves cannot complete a nine-clique. -/
lemma Host.star9 (hG : Host G) {y : V} {P : Finset V} (hyP : y ∉ P) (hP : P.card ≤ 2) {S : Finset V}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ st y P a b) : S.card ≤ 8 := by
  by_contra h
  push Not at h
  obtain ⟨N, hN, hNc⟩ := exists_subset_card_eq (show 9 ≤ S.card by omega)
  refine hG.l23 (Z := insert y P) hNc (by have := card_insert_le y P; omega) ?_ ?_
  · intro a ha b hb hab hadj
    rcases (hS a (hN ha) b (hN hb) hab).resolve_left hadj with ⟨h1, -⟩ | ⟨-, h1⟩
    · rw [h1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem h1
  · intro a ha
    by_cases h1 : a = y
    · refine le_trans (card_le_card ?_) hP
      intro b hb
      rw [mem_filter] at hb
      have := (hS a (hN ha) b (hN hb.1) hb.2.1.symm).resolve_left hb.2.2
      rwa [h1, st_center hyP] at this
    · refine filter_pair_card (a := y) (b := y) ?_
      intro b hb hb'
      have := (hS a (hN ha) b (hN hb) hb'.1.symm).resolve_left hb'.2
      rw [st_leaf h1] at this
      exact Or.inl this.1

lemma cover_two {S : Finset V} {p q : V} (h : ∀ x ∈ S, G.Adj p x ∨ G.Adj q x) :
    S.card ≤ (nb G S p).card + (nb G S q).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  rcases h x hx with h | h
  · exact mem_union_left _ (mem_nb.mpr ⟨hx, h⟩)
  · exact mem_union_right _ (mem_nb.mpr ⟨hx, h⟩)

lemma two_outside {R : Finset V} {p q : V} (hp : p ∉ R) (hq : q ∉ R) (hpq : p ≠ q) :
    2 ≤ (univ \ R).card := by
  rw [← card_pair hpq]
  refine card_le_card ?_
  intro x hx
  rcases eq_or_of_mem_pair hx with h | h <;> rw [h] <;> simp [hp, hq]

/-- One proxy, with a small star among the survivors. -/
lemma Host.proxy1K (hG : Host G) (R : Finset V) {p q : V} (hp : p ∉ R) (hq : q ∉ R) (hpq : p ≠ q)
    (hp5 : (nb G R p).card ≤ 5) (hq5 : (nb G R q).card ≤ 5) (h9 : (nb G R p ∪ nb G R q).card ≤ 9)
    {y : V} {P : Finset V} (hyP : y ∉ P) (hP : P.card ≤ 2)
    (hd : ∀ v ∈ R, ∃ A B : Finset V, (∀ u ∈ R, st y P v u → u ∈ A) ∧ (∀ u ∈ B, u ∉ R ∧ G.Adj v u) ∧
      A.card + (if G.Adj p v ∨ G.Adj q v then 1 else 0) ≤ B.card) :
    ∃ (c : V → Fin 8) (a : Fin 8), PC G R c ∧ (∀ x ∈ P, x ∈ R → y ∈ R → c x ≠ c y) ∧
      a ∈ lst G R c p ∧ a ∈ lst G R c q := by
  have hstar : ∀ S ⊆ R, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b ∨ st y P a b) →
      (∀ x ∈ S, G.Adj p x ∨ G.Adj q x) → S.card ≤ 7 := by
    intro S hSR hS hcov
    by_contra h
    push Not at h
    have h1 : 7 ≤ (S.erase y).card := by
      have := pred_card_le_card_erase (s := S) (a := y); omega
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h1
    have hTS : T ⊆ S := hT.trans (erase_subset _ _)
    have hTq : Clq G T := by
      intro a ha b hb hab
      refine (hS a (hTS ha) b (hTS hb) hab).resolve_right ?_
      rintro (⟨h2, -⟩ | ⟨h2, -⟩)
      · exact (mem_erase.mp (hT ha)).1 h2
      · exact (mem_erase.mp (hT hb)).1 h2
    have h3 : ∀ r, r ∉ R → (nb G R r).card ≤ 5 → (nb G T r).card ≤ 3 := by
      intro r hr h5
      by_contra h4
      push Not at h4
      have h6 := card_le_card (nb_mono (G := G) (hTS.trans hSR) r)
      have h7 := card_sdiff_add_card_eq_card (nb_sub (G := G) T r)
      have := hG.l21c hTq (fun h => hr (hSR (hTS h))) (by omega) (by omega)
      omega
    have h4 := cover_two (G := G) (S := T) (p := p) (q := q) (fun x hx => hcov x (hTS hx))
    have := h3 p hp hp5
    have := h3 q hq hq5
    omega
  obtain ⟨c, e, hc, hcK, hce, -⟩ := hG.mod (ι := Unit) R (st y P) (st_symm _ _) (st_irrefl hyP)
    (fun _ => nb G R p ∪ nb G R q) (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (by have := two_outside hp hq hpq; simp only [Fintype.card_unit]; omega)
    (by
      intro v hv
      obtain ⟨A, B, h1, h2, h3⟩ := hd v hv
      refine hG.pay' A B h1 h2 (le_trans (Nat.add_le_add_left ?_ _) h3)
      split_ifs with h
      · exact card_le_univ _
      · rw [Nat.le_zero, card_eq_zero]
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_union, mem_nb, notMem_empty, iff_false]
        rintro (h' | h')
        · exact h (Or.inl h'.2)
        · exact h (Or.inr h'.2))
    (by intro i; simpa using h9)
    (by
      intro S I hSR hS hSI _
      rcases I.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · rw [h, card_empty, add_zero]
        exact hG.star9 hyP hP hS
      · have h1 : I.card ≤ 1 := card_le_univ I
        have := hstar S hSR hS (by
          intro x hx
          have := hSI i hi hx
          rw [mem_union, mem_nb, mem_nb] at this
          exact this.imp (fun h => h.2) (fun h => h.2))
        omega)
  refine ⟨c, e (), hc, ?_, ?_, ?_⟩
  · intro x hx hxR hyR
    exact hcK x hxR y hyR (Or.inr ⟨rfl, hx⟩)
  · exact mem_lst.mpr fun u hu hadj => hce () u (mem_union_left _ (mem_nb.mpr ⟨hu, hadj⟩)) hu
  · exact mem_lst.mpr fun u hu hadj => hce () u (mem_union_right _ (mem_nb.mpr ⟨hu, hadj⟩)) hu

/-- Two proxies, joined when `J` holds. -/
lemma Host.proxy2 (hG : Host G) (R : Finset V) {p q p' q' : V} (hp : p ∉ R) (hq : q ∉ R)
    (hp' : p' ∉ R) (hq' : q' ∉ R) (hpq : p ≠ q) (h1 : p ≠ p') (h2 : p ≠ q') (h3 : q ≠ p')
    (h4 : q ≠ q') (J : Prop) [Decidable J]
    (h9 : (nb G R p ∪ nb G R q).card + (if J then 1 else 0) ≤ 9)
    (h9' : (nb G R p' ∪ nb G R q').card + (if J then 1 else 0) ≤ 9) :
    ∃ (c : V → Fin 8) (a a' : Fin 8), PC G R c ∧ a ∈ lst G R c p ∧ a ∈ lst G R c q ∧
      a' ∈ lst G R c p' ∧ a' ∈ lst G R c q' ∧ (J → a ≠ a') := by
  have big : ∀ S ⊆ R, Clq G S → S.card = 7 → ∀ r r', r ∉ R → r' ∉ R →
      (∀ x ∈ S, G.Adj r x ∨ G.Adj r' x) → ∃ o, (o = r ∨ o = r') ∧ (S \ nb G S o).card ≤ 1 := by
    intro S hSR hS h7 r r' hr hr' hcov
    have h5 := cover_two (G := G) hcov
    have key : ∀ o, o ∉ R → 4 ≤ (nb G S o).card → (S \ nb G S o).card ≤ 1 := by
      intro o ho h6
      by_contra h
      push Not at h
      have := hG.l21c hS (fun h => ho (hSR h)) (by omega) (by omega)
      omega
    by_cases h6 : 4 ≤ (nb G S r).card
    · exact ⟨r, Or.inl rfl, key r hr h6⟩
    · exact ⟨r', Or.inr rfl, key r' hr' (by omega)⟩
  obtain ⟨c, e, hc, -, hce, hcJ⟩ := hG.mod (ι := Bool) R (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (fun i => if i then nb G R p ∪ nb G R q else nb G R p' ∪ nb G R q') (fun i j => J ∧ i ≠ j)
    (fun _ _ h => ⟨h.1, h.2.symm⟩) (fun _ h => h.2 rfl)
    (by
      have : ({p, q, p'} : Finset V) ⊆ univ \ R := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with h | h | h <;> rw [h] <;> simp [hp, hq, hp']
      have := card_le_card this
      rw [card_insert_of_notMem (by simp [hpq, h1]), card_pair h3] at this
      simp only [Fintype.card_bool]
      omega)
    (by
      intro v hv
      by_cases k1 : G.Adj p v ∨ G.Adj q v
      · obtain ⟨o, ho, hoR, hov⟩ : ∃ o, (o = p ∨ o = q) ∧ o ∉ R ∧ G.Adj v o := by
          rcases k1 with h | h
          · exact ⟨p, Or.inl rfl, hp, h.symm⟩
          · exact ⟨q, Or.inr rfl, hq, h.symm⟩
        by_cases k2 : G.Adj p' v ∨ G.Adj q' v
        · obtain ⟨o', ho', hoR', hov'⟩ : ∃ o, (o = p' ∨ o = q') ∧ o ∉ R ∧ G.Adj v o := by
            rcases k2 with h | h
            · exact ⟨p', Or.inl rfl, hp', h.symm⟩
            · exact ⟨q', Or.inr rfl, hq', h.symm⟩
          have hoo : o ≠ o' := by
            rcases ho with h | h <;> rcases ho' with h' | h' <;> rw [h, h'] <;> assumption
          refine hG.pay' (K := fun _ _ => False) ∅ {o, o'} (fun _ _ h => False.elim h) ?_ ?_
          · intro u hu
            rcases eq_or_of_mem_pair hu with h | h <;> rw [h]
            · exact ⟨hoR, hov⟩
            · exact ⟨hoR', hov'⟩
          · rw [card_pair hoo, card_empty, zero_add]
            exact le_trans (card_le_univ _) (by simp)
        · refine hG.pay' (K := fun _ _ => False) ∅ {o} (fun _ _ h => False.elim h) ?_ ?_
          · intro u hu; rw [mem_singleton.mp hu]; exact ⟨hoR, hov⟩
          · rw [card_singleton, card_empty, zero_add]
            refine le_trans (card_le_card (t := {true}) ?_) (by simp)
            intro i hi
            rw [mem_filter] at hi
            cases i
            · exfalso
              have := hi.2
              simp only [Bool.false_eq_true, if_false, mem_union, mem_nb] at this
              exact k2 (this.imp (fun h => h.2) (fun h => h.2))
            · simp
      · by_cases k2 : G.Adj p' v ∨ G.Adj q' v
        · obtain ⟨o', ho', hoR', hov'⟩ : ∃ o, (o = p' ∨ o = q') ∧ o ∉ R ∧ G.Adj v o := by
            rcases k2 with h | h
            · exact ⟨p', Or.inl rfl, hp', h.symm⟩
            · exact ⟨q', Or.inr rfl, hq', h.symm⟩
          refine hG.pay' (K := fun _ _ => False) ∅ {o'} (fun _ _ h => False.elim h) ?_ ?_
          · intro u hu; rw [mem_singleton.mp hu]; exact ⟨hoR', hov'⟩
          · rw [card_singleton, card_empty, zero_add]
            refine le_trans (card_le_card (t := {false}) ?_) (by simp)
            intro i hi
            rw [mem_filter] at hi
            cases i
            · simp
            · exfalso
              have := hi.2
              simp only [if_true, mem_union, mem_nb] at this
              exact k1 (this.imp (fun h => h.2) (fun h => h.2))
        · refine hG.pay' (K := fun _ _ => False) ∅ ∅ (fun _ _ h => False.elim h) (by simp) ?_
          rw [card_empty, zero_add, Nat.le_zero, card_eq_zero]
          ext i
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          cases i
          · simp only [Bool.false_eq_true, if_false, mem_union, mem_nb]
            exact fun h => k2 (h.imp (fun h => h.2) (fun h => h.2))
          · simp only [if_true, mem_union, mem_nb]
            exact fun h => k1 (h.imp (fun h => h.2) (fun h => h.2)))
    (by
      intro i
      have hJc : ∀ i : Bool, (univ.filter fun j => J ∧ i ≠ j).card ≤ if J then 1 else 0 := by
        intro i
        split_ifs with h
        · refine le_trans (card_le_card (t := {!i}) ?_) (by simp)
          intro j hj
          rw [mem_filter] at hj
          have := hj.2.2
          cases i <;> cases j <;> simp_all
        · simp [h]
      have := hJc i
      cases i
      · simp only [Bool.false_eq_true, if_false] at this ⊢; omega
      · simp only [if_true] at this ⊢; omega)
    (by
      intro S I hSR hS hSI _
      have hSq : Clq G S := fun a ha b hb hab => (hS a ha b hb hab).resolve_right id
      have h8 := hG.clq S hSq
      have hI2 : I.card ≤ 2 := by simpa using card_le_univ I
      have cov : ∀ i ∈ I, ∀ x ∈ S, if i then (G.Adj p x ∨ G.Adj q x) else (G.Adj p' x ∨ G.Adj q' x) := by
        intro i hi x hx
        have := hSI i hi hx
        cases i
        · simp only [Bool.false_eq_true, if_false, mem_union, mem_nb] at this ⊢
          exact this.imp (fun h => h.2) (fun h => h.2)
        · simp only [if_true, mem_union, mem_nb] at this ⊢
          exact this.imp (fun h => h.2) (fun h => h.2)
      -- one proxy
      have one : I.Nonempty → S.card ≤ 7 := by
        rintro ⟨i, hi⟩
        by_contra h
        have h8' : S.card = 8 := by omega
        have k : ∀ r r', r ∉ R → r' ∉ R → (∀ x ∈ S, G.Adj r x ∨ G.Adj r' x) → False := by
          intro r r' hr hr' hcov
          have a1 := cover_two (G := G) hcov
          have a2 := hG.l24 hSq h8' (fun h => hr (hSR h))
          have a3 := hG.l24 hSq h8' (fun h => hr' (hSR h))
          omega
        have := cov i hi
        cases i
        · exact k p' q' hp' hq' (by simpa using this)
        · exact k p q hp hq (by simpa using this)
      by_contra hcon
      have hIne : I.Nonempty := by
        rw [nonempty_iff_ne_empty]; intro h; rw [h, card_empty] at hcon; omega
      have h7 := one hIne
      have hI : I.card = 2 := by omega
      have h7' : S.card = 7 := by omega
      have hIu : I = univ := by
        refine eq_univ_of_card I ?_
        rw [hI, Fintype.card_bool]
      obtain ⟨o, ho, ho1⟩ := big S hSR hSq h7' p q hp hq
        (by simpa using cov true (hIu ▸ mem_univ _))
      obtain ⟨o', ho', ho1'⟩ := big S hSR hSq h7' p' q' hp' hq'
        (by simpa using cov false (hIu ▸ mem_univ _))
      have hoS : o ∉ S := by rcases ho with h | h <;> rw [h]; exacts [fun h => hp (hSR h), fun h => hq (hSR h)]
      have hoS' : o' ∉ S := by
        rcases ho' with h | h <;> rw [h]; exacts [fun h => hp' (hSR h), fun h => hq' (hSR h)]
      have hoo : o ≠ o' := by
        rcases ho with h | h <;> rcases ho' with h' | h' <;> rw [h, h'] <;> assumption
      refine hG.l23 (N := insert o (insert o' S))
        (Z := insert o (insert o' (S \ nb G S o ∪ S \ nb G S o'))) ?_ ?_ ?_ ?_
      · rw [card_insert_of_notMem, card_insert_of_notMem hoS', h7']
        simp [hoo, hoS]
      · have a1 := card_insert_le o (insert o' (S \ nb G S o ∪ S \ nb G S o'))
        have a2 := card_insert_le o' (S \ nb G S o ∪ S \ nb G S o')
        have a3 := card_union_le (S \ nb G S o) (S \ nb G S o')
        omega
      · intro a ha b hb hab hadj
        simp only [mem_insert, mem_union, mem_sdiff, mem_nb] at ha hb ⊢
        rcases ha with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · refine Or.inr (Or.inr ?_)
          rcases hb with h' | h' | h'
          · exact Or.inl ⟨h, fun h'' => hadj (h' ▸ h''.2.symm)⟩
          · exact Or.inr ⟨h, fun h'' => hadj (h' ▸ h''.2.symm)⟩
          · exact absurd (hSq a h b h' hab) hadj
      · intro a ha
        simp only [mem_insert] at ha
        rcases ha with h | h | h
        · refine le_trans (card_le_card (t := insert o' (S \ nb G S o)) ?_)
            (le_trans (card_insert_le _ _) (by omega))
          intro b hb
          simp only [mem_filter, mem_insert, mem_sdiff, mem_nb] at hb ⊢
          rw [h] at hb
          rcases hb.1 with h' | h' | h'
          · exact absurd h' hb.2.1
          · exact Or.inl h'
          · exact Or.inr ⟨h', fun h'' => hb.2.2 h''.2⟩
        · refine le_trans (card_le_card (t := insert o (S \ nb G S o')) ?_)
            (le_trans (card_insert_le _ _) (by omega))
          intro b hb
          simp only [mem_filter, mem_insert, mem_sdiff, mem_nb] at hb ⊢
          rw [h] at hb
          rcases hb.1 with h' | h' | h'
          · exact Or.inl h'
          · exact absurd h' hb.2.1
          · exact Or.inr ⟨h', fun h'' => hb.2.2 h''.2⟩
        · refine filter_pair_card (a := o) (b := o') ?_
          intro b hb hb'
          simp only [mem_insert] at hb
          rcases hb with h' | h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
          · exact absurd (hSq a h b h' hb'.1.symm) hb'.2)
  refine ⟨c, e true, e false, hc, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_lst.mpr fun u hu hadj => hce true u (by simp [hu, hadj]) hu
  · exact mem_lst.mpr fun u hu hadj => hce true u (by simp [hu, hadj]) hu
  · exact mem_lst.mpr fun u hu hadj => hce false u (by simp [hu, hadj]) hu
  · exact mem_lst.mpr fun u hu hadj => hce false u (by simp [hu, hadj]) hu
  · exact fun hJ => hcJ true false ⟨hJ, by simp⟩

/-- One proxy, no other change. -/
lemma Host.proxy1 (hG : Host G) (R : Finset V) {p q : V} (hp : p ∉ R) (hq : q ∉ R) (hpq : p ≠ q)
    (h9 : (nb G R p ∪ nb G R q).card ≤ 9) :
    ∃ (c : V → Fin 8) (a : Fin 8), PC G R c ∧ a ∈ lst G R c p ∧ a ∈ lst G R c q := by
  obtain ⟨c, e, hc, -, hce, -⟩ := hG.mod (ι := Unit) R (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (fun _ => nb G R p ∪ nb G R q) (fun _ _ => False) (fun _ _ h => h) (fun _ h => h)
    (by have := two_outside hp hq hpq; simp only [Fintype.card_unit]; omega)
    (by
      intro v hv
      by_cases k1 : G.Adj p v ∨ G.Adj q v
      · obtain ⟨o, hoR, hov⟩ : ∃ o, o ∉ R ∧ G.Adj v o := by
          rcases k1 with h | h
          · exact ⟨p, hp, h.symm⟩
          · exact ⟨q, hq, h.symm⟩
        refine hG.pay' (K := fun _ _ => False) ∅ {o} (fun _ _ h => False.elim h) ?_ ?_
        · intro u hu; rw [mem_singleton.mp hu]; exact ⟨hoR, hov⟩
        · rw [card_singleton, card_empty, zero_add]
          exact card_le_univ _
      · refine hG.pay' (K := fun _ _ => False) ∅ ∅ (fun _ _ h => False.elim h) (by simp) ?_
        rw [card_empty, zero_add, Nat.le_zero, card_eq_zero]
        ext i
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, mem_union, mem_nb]
        exact fun h => k1 (h.imp (fun h => h.2) (fun h => h.2)))
    (by intro i; simpa using h9)
    (by
      intro S I hSR hS hSI _
      have hSq : Clq G S := fun a ha b hb hab => (hS a ha b hb hab).resolve_right id
      have h8 := hG.clq S hSq
      rcases I.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · rw [h, card_empty, add_zero]; exact h8
      · have h1 : I.card ≤ 1 := card_le_univ I
        by_contra hcon
        have h8' : S.card = 8 := by omega
        have a1 := cover_two (G := G) (S := S) (p := p) (q := q) (by
          intro x hx
          have := hSI i hi hx
          rw [mem_union, mem_nb, mem_nb] at this
          exact this.imp (fun h => h.2) (fun h => h.2))
        have a2 := hG.l24 hSq h8' (fun h => hp (hSR h))
        have a3 := hG.l24 hSq h8' (fun h => hq (hSR h))
        omega)
  refine ⟨c, e (), hc, ?_, ?_⟩
  · exact mem_lst.mpr fun u hu hadj => hce () u (mem_union_left _ (mem_nb.mpr ⟨hu, hadj⟩)) hu
  · exact mem_lst.mpr fun u hu hadj => hce () u (mem_union_right _ (mem_nb.mpr ⟨hu, hadj⟩)) hu

end BK

/- From B6.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Vertices alone in their colour can move to unused colours; two that can move to the same unused
colour are adjacent, when the number of colours is minimum. -/
lemma single_shift {P : Finset V} {L : V → Finset (Fin 8)} {d : V → Fin 8} (hd : PC G P d)
    (hl : ∀ i ∈ P, d i ∈ L i) (hL : ∀ p ∈ P, (nb G P p).card + 2 ≤ (L p).card)
    (hmin : ∀ d' : V → Fin 8, PC G P d' → (∀ i ∈ P, d' i ∈ L i) → (P.image d).card ≤ (P.image d').card) :
    ∃ f : V → Fin 8, (∀ p ∈ P, (∀ q ∈ P, d q = d p → q = p) → f p ∉ P.image d) ∧
      ∀ p ∈ P, (∀ q ∈ P, d q = d p → q = p) → ∀ p' ∈ P, (∀ q ∈ P, d q = d p' → q = p') →
        p ≠ p' → f p = f p' → G.Adj p p' := by
  have h1 : ∀ p ∈ P, (∀ q ∈ P, d q = d p → q = p) → ∃ η ∈ L p, η ∉ P.image d := by
    intro p hp hs
    obtain ⟨η, hη, hη'⟩ : ∃ η ∈ L p, η ∉ insert (d p) ((nb G P p).image d) := by
      apply exists_mem_notMem_of_card_lt_card
      have a1 := card_insert_le (d p) ((nb G P p).image d)
      have a2 : ((nb G P p).image d).card ≤ (nb G P p).card := card_image_le
      have := hL p hp
      omega
    rw [mem_insert, not_or] at hη'
    refine ⟨η, hη, fun hcon => ?_⟩
    have := hmin (Function.update d p η) ?_ ?_
    · have h2 : P.image (Function.update d p η) ⊆ (P.image d).erase (d p) := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        by_cases hxp : x = p
        · rw [hxp, Function.update_self]; exact mem_erase.mpr ⟨hη'.1, hcon⟩
        · rw [Function.update_of_ne hxp]
          exact mem_erase.mpr ⟨fun h => hxp (hs x hx h), mem_image_of_mem d hx⟩
      have h3 := card_le_card h2
      rw [card_erase_of_mem (mem_image_of_mem d hp)] at h3
      have := card_pos.mpr ⟨_, mem_image_of_mem d hp⟩
      omega
    · have hva : ∀ b ∈ P, G.Adj p b → η ≠ d b := by
        intro b hb hab h
        exact hη'.2 (mem_image.mpr ⟨b, mem_nb.mpr ⟨hb, hab⟩, h.symm⟩)
      intro x hx y hy hxy
      by_cases h1 : x = p
      · by_cases h2 : y = p
        · exact absurd (h1.trans h2.symm) hxy.ne
        · rw [h1, Function.update_self, Function.update_of_ne h2]; exact hva y hy (h1 ▸ hxy)
      · by_cases h2 : y = p
        · rw [h2, Function.update_self, Function.update_of_ne h1]; exact (hva x hx (h2 ▸ hxy.symm)).symm
        · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hd x hx y hy hxy
    · intro i hi
      by_cases h1 : i = p
      · rw [h1, Function.update_self]; exact hη
      · rw [Function.update_of_ne h1]; exact hl i hi
  choose! f hf1 hf2 using h1
  refine ⟨f, hf2, ?_⟩
  intro p hp hs p' hp' hs' hne hff
  by_contra hadj
  have := hmin (fun v => if v = p ∨ v = p' then f p else d v) ?_ ?_
  · have h2 : P.image (fun v => if v = p ∨ v = p' then f p else d v) ⊆
        insert (f p) (((P.image d).erase (d p)).erase (d p')) := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      by_cases hxp : x = p ∨ x = p'
      · simp only [if_pos hxp]; exact mem_insert_self _ _
      · simp only [if_neg hxp]
        rw [not_or] at hxp
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hxp.2 (hs' x hx h),
          mem_erase.mpr ⟨fun h => hxp.1 (hs x hx h), mem_image_of_mem d hx⟩⟩)
    have h3 := card_le_card h2
    have h4 := card_insert_le (f p) (((P.image d).erase (d p)).erase (d p'))
    have h5 : d p' ∈ (P.image d).erase (d p) :=
      mem_erase.mpr ⟨fun h => hne (hs p' hp' h).symm, mem_image_of_mem d hp'⟩
    have h6 := card_pos.mpr ⟨_, h5⟩
    rw [card_erase_of_mem h5] at h4
    rw [card_erase_of_mem (mem_image_of_mem d hp)] at h4 h6
    omega
  · intro x hx y hy hxy
    by_cases h1 : x = p ∨ x = p'
    · by_cases h2 : y = p ∨ y = p'
      · exfalso
        rcases h1 with h | h <;> rcases h2 with h' | h' <;> rw [h, h'] at hxy
        · exact hxy.ne rfl
        · exact hadj hxy
        · exact hadj hxy.symm
        · exact hxy.ne rfl
      · simp only [if_pos h1, if_neg h2]
        exact fun h => hf2 p hp hs (h ▸ mem_image_of_mem d hy)
    · by_cases h2 : y = p ∨ y = p'
      · simp only [if_neg h1, if_pos h2]
        exact fun h => hf2 p hp hs (h ▸ mem_image_of_mem d hx)
      · simp only [if_neg h1, if_neg h2]; exact hd x hx y hy hxy
  · intro i hi
    by_cases h1 : i = p ∨ i = p'
    · simp only [if_pos h1]
      rcases h1 with h | h
      · rw [h]; exact hf1 p hp hs
      · rw [h, hff]; exact hf1 p' hp' hs'
    · simp only [if_neg h1]; exact hl i hi

/-- With two unused colours the vertices alone in their colour form two cliques. -/
lemma two_cliques {P : Finset V} {L : V → Finset (Fin 8)} {d : V → Fin 8} (hd : PC G P d)
    (hl : ∀ i ∈ P, d i ∈ L i) (hL : ∀ p ∈ P, (nb G P p).card + 2 ≤ (L p).card)
    (hmin : ∀ d' : V → Fin 8, PC G P d' → (∀ i ∈ P, d' i ∈ L i) → (P.image d).card ≤ (P.image d').card)
    (h6 : 6 ≤ (P.image d).card) {S : Finset V} (hSP : S ⊆ P)
    (hS : ∀ p ∈ S, ∀ q ∈ P, d q = d p → q = p) :
    ∃ A B : Finset V, A ∪ B = S ∧ Disjoint A B ∧ Clq G A ∧ Clq G B := by
  obtain ⟨f, hf1, hf2⟩ := single_shift hd hl hL hmin
  have hUn : (univ \ P.image d).card ≤ 2 := by
    rw [card_univ_diff, Fintype.card_fin]; omega
  obtain ⟨η, hη⟩ : ∃ η : Fin 8, ∀ x ∈ univ \ P.image d, ∀ y ∈ univ \ P.image d, x ≠ η → y ≠ η → x = y := by
    by_cases h : (univ \ P.image d).Nonempty
    · obtain ⟨η, hη⟩ := h
      refine ⟨η, ?_⟩
      intro x hx y hy hxη hyη
      by_contra hxy
      have : ({η, x, y} : Finset (Fin 8)) ⊆ univ \ P.image d := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with h | h | h <;> rw [h] <;> assumption
      have := card_le_card this
      rw [card_insert_of_notMem (by simp [hxη.symm, hyη.symm]), card_pair hxy] at this
      omega
    · rw [not_nonempty_iff_eq_empty] at h
      exact ⟨0, by rw [h]; simp⟩
  have hm : ∀ p ∈ S, f p ∈ univ \ P.image d := fun p hp =>
    mem_sdiff.mpr ⟨mem_univ _, hf1 p (hSP hp) (hS p hp)⟩
  refine ⟨S.filter fun p => f p = η, S.filter fun p => ¬ f p = η, filter_union_filter_not_eq _ _,
    disjoint_filter_filter_not _ _ _, ?_, ?_⟩
  · intro a ha b hb hab
    rw [mem_filter] at ha hb
    exact hf2 a (hSP ha.1) (hS a ha.1) b (hSP hb.1) (hS b hb.1) hab (ha.2.trans hb.2.symm)
  · intro a ha b hb hab
    rw [mem_filter] at ha hb
    exact hf2 a (hSP ha.1) (hS a ha.1) b (hSP hb.1) (hS b hb.1) hab
      (hη _ (hm a ha.1) _ (hm b hb.1) ha.2 hb.2)

/-- The common setting of Lemma 2.5. -/
structure TP (G : SimpleGraph V) [DecidableRel G.Adj] (T P : Finset V) : Prop where
  hT : Clq G T
  h3 : T.card = 3
  hP : ∀ p ∈ P, ∀ t ∈ T, G.Adj p t
  hfull : ∀ p, (∀ t ∈ T, G.Adj p t) → p ∈ P
  h6 : 6 ≤ P.card

namespace TP
variable {T P : Finset V}

lemma disj (h : TP G T P) : Disjoint T P := by
  rw [disjoint_left]
  intro x hx hx'
  exact G.loopless.irrefl _ (h.hP x hx' x hx)

lemma sd (h : TP G T P) : (T ∪ P) \ T = P := by
  rw [union_sdiff_left]; exact sdiff_eq_self_of_disjoint h.disj.symm

lemma u (h : TP G T P) : ∀ u ∈ T, ∀ v ∈ T ∪ P, v ≠ u → G.Adj u v := by
  intro u hu v hv hne
  rcases mem_union.mp hv with h1 | h1
  · exact h.hT u hu v h1 hne.symm
  · exact (h.hP v h1 u hu).symm

lemma nbT (h : TP G T P) {t : V} (ht : t ∈ T) : (nb G (T ∪ P) t).card = P.card + 2 := by
  have : nb G (T ∪ P) t = (T ∪ P).erase t := by
    ext x
    rw [mem_nb, mem_erase]
    exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun h' => ⟨h'.2, h.u t ht x h'.2 h'.1⟩⟩
  rw [this, card_erase_of_mem (mem_union_left _ ht), card_union_of_disjoint h.disj, h.h3]
  omega

lemma nbP (h : TP G T P) {p : V} (hp : p ∈ P) : (nb G (T ∪ P) p).card = (nb G P p).card + 3 := by
  rw [nb_split T (T ∪ P) subset_union_left p, h.sd]
  have : nb G T p = T := by
    ext x; rw [mem_nb]; exact ⟨fun h => h.1, fun hx => ⟨hx, h.hP p hp x hx⟩⟩
  rw [this, h.h3]; omega

lemma no5 (hG : Host G) (h : TP G T P) {K : Finset V} (hKP : K ⊆ P) (hK : Clq G K) : K.card ≤ 4 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K', hK', hK5⟩ := exists_subset_card_eq (show 5 ≤ K.card by omega)
  have hKP' := hK'.trans hKP
  have hq : Clq G (T ∪ K') := h.hT.union (hK.sub hK') (fun a ha b hb _ => (h.hP b (hKP' hb) a ha).symm)
  have hc : (T ∪ K').card = 8 := by
    rw [card_union_of_disjoint (disjoint_of_subset_right hKP' h.disj), h.h3, hK5]
  obtain ⟨p, hp, hp'⟩ := exists_mem_notMem_of_card_lt_card (show K'.card < P.card by have := h.h6; omega)
  have h1 := hG.l24 hq hc (z := p) (by
    rw [mem_union, not_or]
    exact ⟨fun h' => disjoint_left.mp h.disj h' hp, hp'⟩)
  have h2 : T ⊆ nb G (T ∪ K') p := fun t ht => mem_nb.mpr ⟨mem_union_left _ ht, h.hP p hp t ht⟩
  have := card_le_card h2
  have := h.h3
  omega

lemma degP (hG : Host G) (h : TP G T P) {p : V} (hp : p ∈ P) :
    (nb G (univ \ (T ∪ P)) p).card + (nb G P p).card ≤ 6 := by
  have := hG.deg p
  rw [nb_univ_split (T ∪ P) p, h.nbP hp] at this
  omega

lemma lstP (hG : Host G) (h : TP G T P) (c : V → Fin 8) {p : V} (hp : p ∈ P) :
    (nb G P p).card + 2 ≤ (lst G (univ \ (T ∪ P)) c p).card := by
  have := hG.lst_ge (T ∪ P) c p
  rw [h.nbP hp] at this
  omega

/-- A nonedge between two cliques that cover at least five vertices. -/
lemma cross (hG : Host G) (h : TP G T P) {A B : Finset V} (hAB : A ∪ B ⊆ P) (hd : Disjoint A B)
    (hA : Clq G A) (hB : Clq G B) (h5 : 5 ≤ A.card + B.card) :
    ∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b ∧ a ≠ b ∧ A.card ≤ (nb G P a).card + 1 ∧
      B.card ≤ (nb G P b).card + 1 := by
  by_contra hcon
  have : Clq G (A ∪ B) := hA.union hB (by
    intro a ha b hb hab
    by_contra hadj
    refine hcon ⟨a, ha, b, hb, hadj, hab, ?_, ?_⟩
    · have : A.erase a ⊆ nb G P a := fun x hx => mem_nb.mpr
        ⟨hAB (mem_union_left _ (mem_of_mem_erase hx)), hA a ha x (mem_of_mem_erase hx)
          (mem_erase.mp hx).1.symm⟩
      have := card_le_card this
      rw [card_erase_of_mem ha] at this; omega
    · have : B.erase b ⊆ nb G P b := fun x hx => mem_nb.mpr
        ⟨hAB (mem_union_right _ (mem_of_mem_erase hx)), hB b hb x (mem_of_mem_erase hx)
          (mem_erase.mp hx).1.symm⟩
      have := card_le_card this
      rw [card_erase_of_mem hb] at this; omega)
  have h1 := h.no5 hG hAB this
  rw [card_union_of_disjoint hd] at h1
  omega

/-- Extending a common colour at a pair. -/
lemma ext_pair (hG : Host G) (h : TP G T P) {c : V → Fin 8} {x y : V} (hx : x ∈ P) (hy : y ∈ P)
    (hadj : ¬ G.Adj x y) {η : Fin 8} (h1 : η ∈ lst G (univ \ (T ∪ P)) c x)
    (h2 : η ∈ lst G (univ \ (T ∪ P)) c y) :
    ∃ d : V → Fin 8, PC G P d ∧ (∀ i ∈ P, d i ∈ lst G (univ \ (T ∪ P)) c i) ∧ d x = η ∧ d y = η := by
  have := hG.l22e (U := T ∪ P) (C := T) subset_union_left h.u (by have := h.h3; omega) (c := c)
    (B' := {x, y}) (by
      rw [h.sd]
      intro z hz
      rcases eq_or_of_mem_pair hz with e | e <;> rw [e] <;> assumption) (d := fun _ => η) (by
      intro a ha b hb hab
      exfalso
      rcases eq_or_of_mem_pair ha with e | e <;> rcases eq_or_of_mem_pair hb with e' | e' <;>
        rw [e, e'] at hab
      · exact hab.ne rfl
      · exact hadj hab
      · exact hadj hab.symm
      · exact hab.ne rfl) (by
      intro i hi
      rcases eq_or_of_mem_pair hi with e | e <;> rw [e] <;> assumption)
  rw [h.sd] at this
  obtain ⟨d, a1, a2, a3⟩ := this
  exact ⟨d, a1, a2, a3 x (by simp), a3 y (by simp)⟩

/-- The case of six common neighbours. -/
lemma six (hG : Host G) (h : TP G T P) (hn : P.card = 6) : False := by
  set R := univ \ (T ∪ P) with hR
  have hTR : ∀ t ∈ T, t ∉ R := fun t ht h' => (mem_sdiff.mp h').2 (mem_union_left _ ht)
  have hPR : ∀ p ∈ P, p ∉ R := fun p hp h' => (mem_sdiff.mp h').2 (mem_union_right _ hp)
  have hT2 : 2 ≤ T.card := by have := h.h3; omega
  have hUc : (T ∪ P).card = 9 := by rw [card_union_of_disjoint h.disj, h.h3, hn]
  -- consequences of a repeated colour
  have hrep : ∀ {c d : V → Fin 8}, PC G R c → PC G P d → (∀ i ∈ P, d i ∈ lst G R c i) →
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → d p = d q → ∀ t ∈ T, (nb G R t).card = 1 ∧
        ∀ t' ∈ T, ∀ x ∈ nb G R t, ∀ x' ∈ nb G R t', c x = c x' := by
    intro c d hc hd hl p hp q hq hpq he
    have r := hG.l22 (U := T ∪ P) (C := T) subset_union_left h.u hc (d := d) (by rwa [h.sd])
      (by rwa [h.sd]) (p := p) (q := q) (by rwa [h.sd]) (by rwa [h.sd]) hpq he
    obtain ⟨r1, r2, -, -⟩ := r
    have h1 : ∀ u ∈ T, (nb G R u).card = 1 := by
      intro u hu'
      have a1 := r1 u hu'
      have a2 := h.nbT hu'
      have := (hG.tight (W := T ∪ P) (c := c) (i := u) (by omega)).1
      change (nb G (univ \ (T ∪ P)) u).card = 1
      omega
    intro u hu'
    refine ⟨h1 u hu', ?_⟩
    intro u' hu'' x hx x' hx'
    have a1 : c x ∉ lst G R c u := by
      intro h
      rw [mem_nb] at hx
      exact mem_lst.mp h x hx.1 hx.2 rfl
    rw [r2 u hu' u' hu''] at a1
    obtain ⟨y, hy⟩ := card_eq_one.mp (h1 u' hu'')
    rw [hy, mem_singleton] at hx'
    rw [lst, hy, image_singleton, mem_sdiff, not_and, not_not, mem_singleton] at a1
    rw [hx']; exact a1 (mem_univ _)
  obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < T.card)
  -- the possible edge
  obtain ⟨y, Q, hyQ, hQ1, hpay, hinj⟩ : ∃ (y : V) (Q : Finset V), y ∉ Q ∧ Q.card ≤ 1 ∧
      (∀ v ∈ R, ∃ A B : Finset V, (∀ u ∈ R, st y Q v u → u ∈ A) ∧ (B ⊆ T ∧ ∀ u ∈ B, G.Adj v u) ∧
        A.card ≤ B.card) ∧
      ∀ {c d : V → Fin 8}, PC G R c → (∀ x ∈ Q, x ∈ R → y ∈ R → c x ≠ c y) → PC G P d →
        (∀ i ∈ P, d i ∈ lst G R c i) → ∀ p ∈ P, ∀ q ∈ P, d p = d q → p = q := by
    by_cases hall : ∀ t ∈ T, (nb G R t).card = 1
    · obtain ⟨x0, hx0⟩ := card_eq_one.mp (hall t0 ht0)
      have hx0m : x0 ∈ nb G R t0 := by rw [hx0]; simp
      rw [mem_nb] at hx0m
      obtain ⟨t1, ht1, hne⟩ : ∃ t ∈ T, x0 ∉ nb G R t := by
        by_contra hcon
        push Not at hcon
        exact hPR x0 (h.hfull x0 fun t ht => (mem_nb.mp (hcon t ht)).2.symm) hx0m.1
      obtain ⟨x1, hx1⟩ := card_eq_one.mp (hall t1 ht1)
      have hx1m : x1 ∈ nb G R t1 := by rw [hx1]; simp
      have hx01 : x0 ≠ x1 := by rintro rfl; exact hne hx1m
      rw [mem_nb] at hx1m
      refine ⟨x0, {x1}, by simpa using hx01, by simp, ?_, ?_⟩
      · intro v hv
        by_cases h1 : v = x0
        · refine ⟨{x1}, {t0}, ?_, ⟨by simpa using ht0, ?_⟩, by simp⟩
          · intro u _ h'
            rwa [h1, st_center (by simpa using hx01)] at h'
          · intro u hu; rw [mem_singleton.mp hu, h1]; exact hx0m.2.symm
        · by_cases h2 : v = x1
          · refine ⟨{x0}, {t1}, ?_, ⟨by simpa using ht1, ?_⟩, by simp⟩
            · intro u _ h'
              rw [st_leaf h1] at h'
              exact mem_singleton.mpr h'.1
            · intro u hu; rw [mem_singleton.mp hu, h2]; exact hx1m.2.symm
          · refine ⟨∅, ∅, ?_, by simp, le_rfl⟩
            intro u _ h'
            rw [st_leaf h1, mem_singleton] at h'
            exact absurd h'.2 h2
      · intro c d hc hsep hd hl p hp q hq he
        by_contra hpq
        have := (hrep hc hd hl p hp q hq hpq he t1 ht1).2 t0 ht0 x1 (mem_nb.mpr hx1m) x0 (mem_nb.mpr hx0m)
        exact hsep x1 (by simp) hx1m.1 hx0m.1 this
    · push Not at hall
      obtain ⟨t, ht, ht'⟩ := hall
      refine ⟨t0, ∅, by simp, by simp, ?_, ?_⟩
      · intro v _
        refine ⟨∅, ∅, ?_, by simp, le_rfl⟩
        rintro u - (⟨-, h'⟩ | ⟨-, h'⟩) <;> simp at h'
      · intro c d hc _ hd hl p hp q hq he
        by_contra hpq
        exact ht' (hrep hc hd hl p hp q hq hpq he t ht).1
  have hRpos : 0 < (univ \ R).card := by
    rw [hR, sdiff_sdiff_right_self]; exact card_pos.mpr ⟨t0, by simp [ht0]⟩
  obtain ⟨c, hc, hcK⟩ := hG.addK2 R hRpos (st y Q) (st_symm _ _) (st_irrefl hyQ) (insert y Q)
    (by have := card_insert_le y Q; omega) (by
      rintro a b (⟨h1, -⟩ | ⟨-, h1⟩)
      · rw [h1]; exact mem_insert_self _ _
      · exact mem_insert_of_mem h1) (by
      intro a _
      by_cases h1 : a = y
      · refine le_trans (card_le_card (t := Q) ?_) (by omega)
        intro x hx
        rw [mem_filter, h1, st_center hyQ] at hx
        exact hx.2
      · refine filter_pair_card (a := y) (b := y) ?_
        intro x _ hx
        rw [st_leaf h1] at hx
        exact Or.inl hx.1) (by
      intro v hv
      obtain ⟨A, B, h1, h2, h3⟩ := hpay v hv
      exact hG.pay (K := st y Q) A B h1 (fun u hu => ⟨hTR u (h2.1 hu), h2.2 u hu⟩) h3)
  have hsep : ∀ x ∈ Q, x ∈ R → y ∈ R → c x ≠ c y := fun x hx hxR hyR =>
    hcK x hxR y hyR (Or.inr ⟨rfl, hx⟩)
  obtain ⟨d, hd, hl, -⟩ := hG.l22e (U := T ∪ P) (C := T) subset_union_left h.u hT2 (c := c)
    (B' := ∅) (by simp) (d := fun _ => 0) (by intro a ha; simp at ha) (by simp)
  rw [h.sd] at hd hl
  have him : ∀ d' : V → Fin 8, PC G P d' → (∀ i ∈ P, d' i ∈ lst G R c i) → (P.image d').card = 6 := by
    intro d' h1 h2
    rw [← hn]
    exact card_image_of_injOn fun a ha b hb hab => hinj hc hsep h1 h2 a ha b hb hab
  obtain ⟨A, B, hAB, hdis, hA, hB⟩ := two_cliques hd hl (fun p hp => h.lstP hG c hp)
    (fun d' h1 h2 => by rw [him d hd hl, him d' h1 h2]) (by rw [him d hd hl]) (Subset.refl P)
    (fun p hp q hq he => hinj hc hsep hd hl q hq p hp he)
  have hABc : A.card + B.card = 6 := by rw [← card_union_of_disjoint hdis, hAB, hn]
  have hA4 := h.no5 hG (hAB ▸ subset_union_left) hA
  have hB4 := h.no5 hG (hAB ▸ subset_union_right) hB
  obtain ⟨a, ha, b, hb, hadj, hab, da, db⟩ := h.cross hG hAB.subset hdis hA hB (by omega)
  have haP : a ∈ P := hAB ▸ mem_union_left _ ha
  have hbP : b ∈ P := hAB ▸ mem_union_right _ hb
  have ea : (nb G R a).card + (nb G P a).card ≤ 6 := h.degP hG haP
  have eb : (nb G R b).card + (nb G P b).card ≤ 6 := h.degP hG hbP
  obtain ⟨c', η, hc', hsep', h1, h2⟩ := hG.proxy1K R (hPR a haP) (hPR b hbP) hab (by omega) (by omega)
    (by have := card_union_le (nb G R a) (nb G R b); omega) hyQ (by omega) (by
      intro v hv
      obtain ⟨A', B', h1, h2, h3⟩ := hpay v hv
      by_cases h4 : G.Adj a v ∨ G.Adj b v
      · obtain ⟨o, hoP, ho⟩ : ∃ o ∈ P, G.Adj v o := by
          rcases h4 with h4 | h4
          · exact ⟨a, haP, h4.symm⟩
          · exact ⟨b, hbP, h4.symm⟩
        refine ⟨A', insert o B', h1, ?_, ?_⟩
        · intro u hu
          rcases mem_insert.mp hu with e | e
          · rw [e]; exact ⟨hPR o hoP, ho⟩
          · exact ⟨hTR u (h2.1 e), h2.2 u e⟩
        · rw [if_pos h4, card_insert_of_notMem (fun h' => disjoint_left.mp h.disj (h2.1 h') hoP)]
          omega
      · refine ⟨A', B', h1, fun u hu => ⟨hTR u (h2.1 hu), h2.2 u hu⟩, ?_⟩
        rw [if_neg h4]; omega)
  obtain ⟨d', k1, k2, k3, k4⟩ := h.ext_pair hG haP hbP hadj h1 h2
  exact hab (hinj hc' hsep' k1 k2 a haP b hbP (k3.trans k4.symm))

set_option maxHeartbeats 2000000 in
/-- The case of seven common neighbours. -/
lemma seven (hG : Host G) (h : TP G T P) (hn : P.card = 7) : False := by
  set R := univ \ (T ∪ P) with hR
  have hPR : ∀ p ∈ P, p ∉ R := fun p hp h' => (mem_sdiff.mp h').2 (mem_union_right _ hp)
  have hT2 : 2 ≤ T.card := by have := h.h3; omega
  obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < T.card)
  -- a repeated pair is the only one
  have hrep : ∀ {c d : V → Fin 8}, PC G R c → PC G P d → (∀ i ∈ P, d i ∈ lst G R c i) →
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → d p = d q →
        (∀ p' ∈ P, ∀ q' ∈ P, p' ≠ q' → d p' = d q' → (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)) := by
    intro c d hc hd hl p hp q hq hpq he
    have r := hG.l22 (U := T ∪ P) (C := T) subset_union_left h.u hc (d := d) (by rwa [h.sd])
      (by rwa [h.sd]) (p := p) (q := q) (by rwa [h.sd]) (by rwa [h.sd]) hpq he
    rw [h.sd] at r
    exact r.2.2.2
  have hge : ∀ {c d : V → Fin 8}, PC G R c → PC G P d → (∀ i ∈ P, d i ∈ lst G R c i) →
      6 ≤ (P.image d).card := by
    intro c d hc hd hl
    by_cases hi : ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d p = d q
    · obtain ⟨p, hp, q, hq, hpq, he⟩ := hi
      have h1 : ((P.erase p).image d).card = (P.erase p).card := by
        refine card_image_of_injOn ?_
        intro a ha b hb hab
        rw [mem_coe, mem_erase] at ha hb
        by_contra hne
        rcases hrep hc hd hl p hp q hq hpq he a ha.2 b hb.2 hne hab with e | e
        · exact ha.1 e.1
        · exact hb.1 e.2
      have h2 := card_le_card (image_subset_image (f := d) (erase_subset p P))
      rw [h1, card_erase_of_mem hp, hn] at h2
      exact h2
    · push Not at hi
      have : (P.image d).card = P.card := card_image_of_injOn fun a ha b hb hab => by
        by_contra hne
        exact hi a ha b hb hne hab
      omega
  -- the two cliques of singletons
  have part : ∀ {c d : V → Fin 8}, PC G R c → PC G P d → (∀ i ∈ P, d i ∈ lst G R c i) →
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → d p = d q → ∃ A B : Finset V, A ∪ B = (P.erase p).erase q ∧
        Disjoint A B ∧ Clq G A ∧ Clq G B ∧ A.card + B.card = 5 := by
    intro c d hc hd hl p hp q hq hpq he
    have hr := hrep hc hd hl p hp q hq hpq he
    have h6 := hge hc hd hl
    have h6' : (P.image d).card ≤ 6 := by
      have : P.image d ⊆ (P.erase p).image d := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        by_cases hxp : x = p
        · rw [hxp, he]; exact mem_image_of_mem d (mem_erase.mpr ⟨hpq.symm, hq⟩)
        · exact mem_image_of_mem d (mem_erase.mpr ⟨hxp, hx⟩)
      have := card_le_card this
      have h3 : ((P.erase p).image d).card ≤ (P.erase p).card := card_image_le
      rw [card_erase_of_mem hp, hn] at h3
      omega
    obtain ⟨A, B, h1, h2, h3, h4⟩ := two_cliques hd hl (fun p hp => h.lstP hG c hp)
      (fun d' k1 k2 => by have := hge hc k1 k2; omega) h6
      (S := (P.erase p).erase q) ((erase_subset _ _).trans (erase_subset _ _)) (by
        intro a ha b hb hab
        rw [mem_erase, mem_erase] at ha
        by_contra hne
        rcases hr b hb a ha.2.2 hne hab with e | e
        · exact ha.1 e.2
        · exact ha.2.1 e.2)
    refine ⟨A, B, h1, h2, h3, h4, ?_⟩
    rw [← card_union_of_disjoint h2, h1, card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩),
      card_erase_of_mem hp, hn]
  have hRpos : 0 < (univ \ R).card := by
    rw [hR, sdiff_sdiff_right_self]; exact card_pos.mpr ⟨t0, by simp [ht0]⟩
  -- a nonedge of degree sum at least three
  have hstart : ∃ a ∈ P, ∃ b ∈ P, ¬ G.Adj a b ∧ a ≠ b ∧ 3 ≤ (nb G P a).card + (nb G P b).card := by
    obtain ⟨c, hc⟩ := hG.col R hRpos
    obtain ⟨d, hd, hl, -⟩ := hG.l22e (U := T ∪ P) (C := T) subset_union_left h.u hT2 (c := c)
      (B' := ∅) (by simp) (d := fun _ => 0) (by intro a ha; simp at ha) (by simp)
    rw [h.sd] at hd hl
    by_cases hi : ∃ d : V → Fin 8, PC G P d ∧ (∀ i ∈ P, d i ∈ lst G R c i) ∧
        ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d p = d q
    · obtain ⟨d, hd, hl, p, hp, q, hq, hpq, he⟩ := hi
      obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := part hc hd hl p hp q hq hpq he
      have hABP : A ∪ B ⊆ P := h1 ▸ (erase_subset _ _).trans (erase_subset _ _)
      obtain ⟨a, ha, b, hb, k1, k2, k3, k4⟩ := h.cross hG hABP h2 h3 h4 (by omega)
      exact ⟨a, hABP (mem_union_left _ ha), b, hABP (mem_union_right _ hb), k1, k2, by omega⟩
    · exfalso
      have hinj : ∀ d : V → Fin 8, PC G P d → (∀ i ∈ P, d i ∈ lst G R c i) →
          ∀ p ∈ P, ∀ q ∈ P, d p = d q → p = q := by
        intro d h1 h2 p hp q hq he
        by_contra hpq
        exact hi ⟨d, h1, h2, p, hp, q, hq, hpq, he⟩
      have him : ∀ d : V → Fin 8, PC G P d → (∀ i ∈ P, d i ∈ lst G R c i) → (P.image d).card = 7 := by
        intro d h1 h2
        rw [← hn]
        exact card_image_of_injOn fun a ha b hb hab => hinj d h1 h2 a ha b hb hab
      obtain ⟨f, hf1, hf2⟩ := single_shift hd hl (fun p hp => h.lstP hG c hp)
        (fun d' h1 h2 => by rw [him d hd hl, him d' h1 h2])
      have hs : ∀ p ∈ P, ∀ q ∈ P, d q = d p → q = p := fun p hp q hq he => hinj d hd hl q hq p hp he
      have : Clq G P := by
        intro a ha b hb hab
        refine hf2 a ha (hs a ha) b hb (hs b hb) hab ?_
        by_contra hne
        have h1 : ({f a, f b} : Finset (Fin 8)) ⊆ univ \ P.image d := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with e | e <;> rw [e]
          · exact mem_sdiff.mpr ⟨mem_univ _, hf1 a ha (hs a ha)⟩
          · exact mem_sdiff.mpr ⟨mem_univ _, hf1 b hb (hs b hb)⟩
        have := card_le_card h1
        rw [card_pair hne, card_univ_diff, Fintype.card_fin, him d hd hl] at this
        omega
      have := h.no5 hG (Subset.refl P) this
      omega
  -- a nonedge of maximum degree sum
  obtain ⟨⟨x, y⟩, hxy, hmax⟩ := exists_max_image ((P ×ˢ P).filter fun e => ¬ G.Adj e.1 e.2 ∧ e.1 ≠ e.2)
    (fun e => (nb G P e.1).card + (nb G P e.2).card) (by
      obtain ⟨a, ha, b, hb, k1, k2, -⟩ := hstart
      exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, k1, k2⟩⟩)
  rw [mem_filter, mem_product] at hxy
  obtain ⟨⟨hx, hy⟩, hadj, hne⟩ := hxy
  simp only at hx hy hadj hne hmax
  have hmax' : ∀ a ∈ P, ∀ b ∈ P, ¬ G.Adj a b → a ≠ b →
      (nb G P a).card + (nb G P b).card ≤ (nb G P x).card + (nb G P y).card :=
    fun a ha b hb k1 k2 => hmax (a, b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, k1, k2⟩)
  have h3 : 3 ≤ (nb G P x).card + (nb G P y).card := by
    obtain ⟨a, ha, b, hb, k1, k2, k3⟩ := hstart
    exact k3.trans (hmax' a ha b hb k1 k2)
  have ex : (nb G R x).card + (nb G P x).card ≤ 6 := h.degP hG hx
  have ey : (nb G R y).card + (nb G P y).card ≤ 6 := h.degP hG hy
  obtain ⟨c, η, hc, h1, h2⟩ := hG.proxy1 R (hPR x hx) (hPR y hy) hne
    (by have := card_union_le (nb G R x) (nb G R y); omega)
  obtain ⟨d, hd, hl, k1, k2⟩ := h.ext_pair hG hx hy hadj h1 h2
  obtain ⟨A, B, hAB, hdis, hA, hB, h5⟩ := part hc hd hl x hx y hy hne (k1.trans k2.symm)
  have hABP : A ∪ B ⊆ P := hAB ▸ (erase_subset _ _).trans (erase_subset _ _)
  have hABx : ∀ v ∈ A ∪ B, v ≠ x ∧ v ≠ y := by
    intro v hv
    rw [hAB, mem_erase, mem_erase] at hv
    exact ⟨hv.2.1, hv.1⟩
  -- a cross nonedge of degree sum at least four
  obtain ⟨z, hz, w, hw, hzw, hzwn, hsum⟩ : ∃ z ∈ A, ∃ w ∈ B, ¬ G.Adj z w ∧ z ≠ w ∧
      4 ≤ (nb G P z).card + (nb G P w).card := by
    by_contra hcon
    push Not at hcon
    have hdA : ∀ a ∈ A, A.erase a ⊆ nb G P a := fun a ha x hx => mem_nb.mpr
      ⟨hABP (mem_union_left _ (mem_of_mem_erase hx)), hA a ha x (mem_of_mem_erase hx)
        (mem_erase.mp hx).1.symm⟩
    have hdB : ∀ b ∈ B, B.erase b ⊆ nb G P b := fun b hb x hx => mem_nb.mpr
      ⟨hABP (mem_union_right _ (mem_of_mem_erase hx)), hB b hb x (mem_of_mem_erase hx)
        (mem_erase.mp hx).1.symm⟩
    have hABne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
      rintro a ha b hb rfl; exact disjoint_left.mp hdis ha hb
    have only : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → nb G P a = A.erase a ∧ nb G P b = B.erase b := by
      intro a ha b hb hab
      have a1 := hcon a ha b hb hab (hABne a ha b hb)
      have a2 := card_le_card (hdA a ha)
      have a3 := card_le_card (hdB b hb)
      rw [card_erase_of_mem ha] at a2
      rw [card_erase_of_mem hb] at a3
      have a4 := card_pos.mpr ⟨a, ha⟩
      have a5 := card_pos.mpr ⟨b, hb⟩
      constructor
      · symm; refine eq_of_subset_of_card_le (hdA a ha) ?_
        rw [card_erase_of_mem ha]; omega
      · symm; refine eq_of_subset_of_card_le (hdB b hb) ?_
        rw [card_erase_of_mem hb]; omega
    obtain ⟨a, ha, b, hb, hab, -, -, -⟩ := h.cross hG hABP hdis hA hB (by omega)
    have hB' : ∀ b' ∈ B, nb G P b' = B.erase b' := by
      intro b' hb'
      refine (only a ha b' hb' ?_).2
      intro h'
      have : b' ∈ nb G P a := mem_nb.mpr ⟨hABP (mem_union_right _ hb'), h'⟩
      rw [(only a ha b hb hab).1] at this
      exact hABne b' (mem_of_mem_erase this) b' hb' rfl
    have hA' : ∀ a' ∈ A, nb G P a' = A.erase a' := by
      intro a' ha'
      refine (only a' ha' b hb ?_).1
      intro h'
      have : a' ∈ nb G P b := mem_nb.mpr ⟨hABP (mem_union_left _ ha'), h'.symm⟩
      rw [(only a ha b hb hab).2] at this
      exact hABne a' ha' a' (mem_of_mem_erase this) rfl
    have hzero : ∀ o ∈ P, (o = x ∨ o = y) → nb G P o = ∅ := by
      intro o ho ho'
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      rw [mem_nb] at hv
      have hvn : v ≠ x ∧ v ≠ y := by
        constructor
        · rintro rfl
          rcases ho' with e | e <;> rw [e] at hv
          · exact hv.2.ne rfl
          · exact hadj hv.2.symm
        · rintro rfl
          rcases ho' with e | e <;> rw [e] at hv
          · exact hadj hv.2
          · exact hv.2.ne rfl
      have hvAB : v ∈ A ∪ B := by
        rw [hAB, mem_erase, mem_erase]; exact ⟨hvn.2, hvn.1, hv.1⟩
      have hon : o ∈ nb G P v := mem_nb.mpr ⟨ho, hv.2.symm⟩
      rcases mem_union.mp hvAB with e | e
      · rw [hA' v e] at hon
        have := hABx o (mem_union_left _ (mem_of_mem_erase hon))
        exact ho'.elim this.1 this.2
      · rw [hB' v e] at hon
        have := hABx o (mem_union_right _ (mem_of_mem_erase hon))
        exact ho'.elim this.1 this.2
    rw [hzero x hx (Or.inl rfl), hzero y hy (Or.inr rfl), card_empty] at h3
    omega
  have hzP := hABP (mem_union_left _ hz)
  have hwP := hABP (mem_union_right _ hw)
  have hzx := hABx z (mem_union_left _ hz)
  have hwx := hABx w (mem_union_right _ hw)
  have h4 := hmax' z hzP w hwP hzw hzwn
  have ez : (nb G R z).card + (nb G P z).card ≤ 6 := h.degP hG hzP
  have ew : (nb G R w).card + (nb G P w).card ≤ 6 := h.degP hG hwP
  obtain ⟨c', a, a', hc', b1, b2, b3, b4, b5⟩ := hG.proxy2 R (hPR x hx) (hPR y hy) (hPR z hzP) (hPR w hwP)
    hne hzx.1.symm hwx.1.symm hzx.2.symm hwx.2.symm True
    (by have := card_union_le (nb G R x) (nb G R y); simp only [if_true]; omega)
    (by have := card_union_le (nb G R z) (nb G R w); simp only [if_true]; omega)
  have hTP : ∀ v ∈ ({x, y, z, w} : Finset V), v ∈ P := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with e | e | e | e <;> rw [e] <;> assumption
  refine hG.l22two (U := T ∪ P) (C := T) subset_union_left h.u hT2 hc' (B' := {x, y, z, w})
    (by rw [h.sd]; exact hTP) (d := fun v => if v = x ∨ v = y then a else a') ?_ ?_
    (p := x) (q := y) (p' := z) (q' := w) (by simp) (by simp) hne (by simp) (by simp) (by simp)
    hzwn ?_ ?_
  · intro v hv v' hv' hvv
    simp only [mem_insert, mem_singleton] at hv hv'
    by_cases e1 : v = x ∨ v = y
    · by_cases e2 : v' = x ∨ v' = y
      · exfalso
        rcases e1 with e | e <;> rcases e2 with e' | e' <;> rw [e, e'] at hvv
        · exact hvv.ne rfl
        · exact hadj hvv
        · exact hadj hvv.symm
        · exact hvv.ne rfl
      · simp only [if_pos e1, if_neg e2]; exact b5 trivial
    · by_cases e2 : v' = x ∨ v' = y
      · simp only [if_neg e1, if_pos e2]; exact (b5 trivial).symm
      · exfalso
        have e1' : v = z ∨ v = w := by tauto
        have e2' : v' = z ∨ v' = w := by tauto
        rcases e1' with e | e <;> rcases e2' with e' | e' <;> rw [e, e'] at hvv
        · exact hvv.ne rfl
        · exact hzw hvv
        · exact hzw hvv.symm
        · exact hvv.ne rfl
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with e | e | e | e
    · simp only [e, true_or, if_true]; exact b1
    · simp only [e, or_true, if_true]; exact b2
    · have : ¬ (v = x ∨ v = y) := by rw [e, not_or]; exact hzx
      simp only [if_neg this]; rw [e]; exact b3
    · have : ¬ (v = x ∨ v = y) := by rw [e, not_or]; exact hwx
      simp only [if_neg this]; rw [e]; exact b4
  · have e1 : ¬ (z = x ∨ z = y) := by rw [not_or]; exact hzx
    have e2 : ¬ (w = x ∨ w = y) := by rw [not_or]; exact hwx
    simp only [if_neg e1, if_neg e2]
  · rintro (⟨e, -⟩ | ⟨e, -⟩)
    · exact hzx.1 e
    · exact hzx.2 e

end TP

/-- Lemma 2.5: every triangle has at most five common neighbours. -/
lemma Host.l25 (hG : Host G) {T : Finset V} (hT : Clq G T) (h3 : T.card = 3) {P : Finset V}
    (hP : ∀ p ∈ P, ∀ t ∈ T, G.Adj p t) : P.card ≤ 5 := by
  by_contra hcon
  push Not at hcon
  set Q := univ.filter fun p => ∀ t ∈ T, G.Adj p t with hQ
  have hPQ : P ⊆ Q := fun p hp => mem_filter.mpr ⟨mem_univ _, hP p hp⟩
  have h : TP G T Q := ⟨hT, h3, fun p hp => (mem_filter.mp hp).2,
    fun p hp => mem_filter.mpr ⟨mem_univ _, hp⟩, by have := card_le_card hPQ; omega⟩
  obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < T.card)
  have h7 : Q.card ≤ 7 := by
    have h1 := hG.deg t0
    rw [nb_univ_split (T ∪ Q) t0, h.nbT ht0] at h1
    omega
  have h6 := h.h6
  rcases (by omega : Q.card = 6 ∨ Q.card = 7) with e | e
  · exact h.six hG e
  · exact h.seven hG e

end BK

/- From B7.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Host.pay2 (hG : Host G) {R : Finset V} {K : V → V → Prop} [DecidableRel K] {v : V}
    (A B : Finset V) (hA : ∀ u ∈ R, K v u → ¬ G.Adj v u → u ∈ A) (hB : ∀ u ∈ B, u ∉ R ∧ G.Adj v u)
    (h : A.card ≤ B.card) : (R.filter fun u => G.Adj v u ∨ K v u).card ≤ 9 := by
  have := hG.pay (R := R) (K := fun a b => K a b ∧ ¬ G.Adj a b) (v := v) A B
    (fun u hu h => hA u hu h.1 h.2) hB h
  refine le_trans (card_le_card ?_) this
  intro x hx
  rw [mem_filter] at hx ⊢
  tauto

/-- Adding edges on at most six endpoints. -/
lemma Host.addE6 (hG : Host G) (R : Finset V) (hR : 0 < (univ \ R).card)
    (K : V → V → Prop) [DecidableRel K] (hKs : ∀ a b, K a b → K b a) (hKi : ∀ a, ¬ K a a)
    (Z : Finset V) (hZ : Z.card ≤ 6) (hKZ : ∀ a b, K a b → a ∈ Z)
    (hd : ∀ v ∈ R, (R.filter fun u => G.Adj v u ∨ K v u).card ≤ 9) :
    ∃ c : V → Fin 8, PC G R c ∧ ∀ a ∈ R, ∀ b ∈ R, K a b → c a ≠ c b := by
  refine hG.addE R hR K hKs hKi hd ?_
  intro S hS hSK
  by_contra h
  push Not at h
  obtain ⟨N, hN, hNc⟩ := exists_subset_card_eq (show 9 ≤ S.card by omega)
  have h3 : 3 ≤ (N \ Z).card := by
    have := le_card_sdiff Z N; omega
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h3
  have hTN : T ⊆ N := hT.trans sdiff_subset
  have hadj : ∀ t ∈ T, ∀ b ∈ N, t ≠ b → G.Adj t b := by
    intro t ht b hb hne
    refine (hSK t (hN (hTN ht)) b (hN hb) hne).resolve_right ?_
    exact fun h => (mem_sdiff.mp (hT ht)).2 (hKZ t b h)
  have := hG.l25 (T := T) (P := N \ T) (fun a ha b hb hab => hadj a ha b (hTN hb) hab) hTc (by
    intro p hp t ht
    rw [mem_sdiff] at hp
    exact (hadj t ht p hp.1 (by rintro rfl; exact hp.2 ht)).symm)
  have h4 := card_sdiff_add_card_eq_card hTN
  omega

namespace Core
variable {C T : Finset V}

lemma disj (h : Core G C T) : Disjoint C T := by
  rw [disjoint_left]; intro x hx hx'; exact (h.hCT x hx x hx').ne rfl

lemma card (h : Core G C T) : (C ∪ T).card = C.card + T.card := card_union_of_disjoint h.disj

lemma sd (h : Core G C T) : (C ∪ T) \ C = T := by
  rw [union_sdiff_left]; exact sdiff_eq_self_of_disjoint h.disj.symm

lemma u (h : Core G C T) : ∀ u ∈ C, ∀ v ∈ C ∪ T, v ≠ u → G.Adj u v := by
  intro u hu v hv hne
  rcases mem_union.mp hv with h1 | h1
  · exact h.hC u hu v h1 hne.symm
  · exact h.hCT u hu v h1

lemma nbC (h : Core G C T) {u : V} (hu : u ∈ C) : (nb G (C ∪ T) u).card + 1 = C.card + T.card := by
  have : nb G (C ∪ T) u = (C ∪ T).erase u := by
    ext x
    rw [mem_nb, mem_erase]
    exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun h' => ⟨h'.2, h.u u hu x h'.2 h'.1⟩⟩
  rw [this, card_erase_of_mem (mem_union_left _ hu), h.card]
  have := h.c4
  omega

lemma lstT (hG : Host G) (h : Core G C T) (c : V → Fin 8) {t : V} (ht : t ∈ T) :
    C.card ≤ (lst G (univ \ (C ∪ T)) c t).card + 1 := by
  refine le_trans (card_le_card ?_) (hG.lst_ge (C ∪ T) c t)
  intro x hx
  exact mem_nb.mpr ⟨mem_union_left _ hx, (h.hCT x hx t ht).symm⟩

lemma lstC (hG : Host G) (h : Core G C T) (c : V → Fin 8) {u : V} (hu : u ∈ C) :
    C.card + T.card ≤ (lst G (univ \ (C ∪ T)) c u).card + 2 := by
  have := hG.lst_ge (C ∪ T) c u
  have := h.nbC hu
  omega

/-- A common colour on two tips. -/
lemma pair (hG : Host G) (h : Core G C T) {c : V → Fin 8} (hc : PC G (univ \ (C ∪ T)) c) {B : Finset V}
    (hB : B ⊆ T) {d : V → Fin 8} (hl : ∀ i ∈ B, d i ∈ lst G (univ \ (C ∪ T)) c i) {p q : V}
    (hp : p ∈ B) (hq : q ∈ B) (hpq : p ≠ q) (he : d p = d q) :
    (∀ u ∈ C, (lst G (univ \ (C ∪ T)) c u).card + 2 = C.card + T.card) ∧
    (∀ u ∈ C, ∀ u' ∈ C, lst G (univ \ (C ∪ T)) c u = lst G (univ \ (C ∪ T)) c u') ∧
    ∀ u ∈ C, ∀ v ∈ B, d v ∈ lst G (univ \ (C ∪ T)) c u := by
  have := hG.l22one (U := C ∪ T) (C := C) subset_union_left h.u (by have := h.c4; omega) hc (B' := B)
    (by rwa [h.sd]) (d := d) (fun a ha b hb hab => absurd hab (h.hT a (hB ha) b (hB hb))) hl hp hq hpq he
  rwa [h.card] at this

lemma three_lists {A B D : Finset (Fin 8)} (hA : 3 ≤ A.card) (hB : 3 ≤ B.card) (hD : 3 ≤ D.card) :
    (A ∩ B).Nonempty ∨ (A ∩ D).Nonempty ∨ (B ∩ D).Nonempty := by
  by_contra hcon
  simp only [not_or, not_nonempty_iff_eq_empty] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have e1 := card_union_add_card_inter A B
  have e2 := card_union_add_card_inter (A ∪ B) D
  rw [h1, card_empty] at e1
  rw [union_inter_distrib_right, h2, h3, union_empty, card_empty] at e2
  have : (A ∪ B ∪ D).card ≤ 8 := by simpa using card_le_univ (A ∪ B ∪ D)
  omega

/-- Lemma 2.7. -/
lemma l27 (hG : Host G) (h : Core G C T) {c : V → Fin 8} (hc : PC G (univ \ (C ∪ T)) c) :
    (∀ u ∈ C, (lst G (univ \ (C ∪ T)) c u).card + 2 = C.card + T.card) ∧
    ∀ u ∈ C, ∀ u' ∈ C, lst G (univ \ (C ∪ T)) c u = lst G (univ \ (C ∪ T)) c u' := by
  have c4 := h.c4
  have t2 := h.t2
  by_cases hsh : ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧
      (lst G (univ \ (C ∪ T)) c p ∩ lst G (univ \ (C ∪ T)) c q).Nonempty
  · obtain ⟨p, hp, q, hq, hpq, a, ha⟩ := hsh
    rw [mem_inter] at ha
    have := h.pair hG hc (B := {p, q}) (d := fun _ => a) (by
      intro x hx; rcases eq_or_of_mem_pair hx with e | e <;> rw [e] <;> assumption) (by
      intro i hi
      rcases eq_or_of_mem_pair hi with e | e <;> rw [e]
      · exact ha.1
      · exact ha.2) (p := p) (q := q) (by simp) (by simp) hpq rfl
    exact ⟨this.1, this.2.1⟩
  · push Not at hsh
    have hl3 : ∀ t ∈ T, 3 ≤ (lst G (univ \ (C ∪ T)) c t).card := by
      intro t ht; have := h.lstT hG c ht; omega
    have hT2 : T.card = 2 := by
      by_contra hne
      obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3⟩ := two_lt_card.mp (show 2 < T.card by omega)
      rcases three_lists (hl3 p hp) (hl3 q hq) (hl3 r hr) with e | e | e
      · rw [hsh p hp q hq h1] at e; simp at e
      · rw [hsh p hp r hr h2] at e; simp at e
      · rw [hsh q hq r hr h3] at e; simp at e
    obtain ⟨p, q, hpq, hTe⟩ := card_eq_two.mp hT2
    have hpT : p ∈ T := by rw [hTe]; simp
    have hqT : q ∈ T := by rw [hTe]; simp
    have hfail : ¬ ∃ d : V → Fin 8, (∀ i ∈ C ∪ T, d i ∈ lst G (univ \ (C ∪ T)) c i) ∧
        ∀ i ∈ C ∪ T, ∀ j ∈ C ∪ T, d i = d j → i = j := by
      rintro ⟨d, h1, h2⟩
      exact hG.no_ext hc (d := d) (fun a ha b hb hab he => hab.ne (h2 a ha b hb he)) h1
    obtain ⟨X, hX, hXc⟩ := hall_fail _ _ 0 hfail
    have hsubT : X ∩ T ⊆ T := inter_subset_right
    have hXsplit : X.card ≤ (X ∩ C).card + (X ∩ T).card := by
      have : X = (X ∩ C) ∪ (X ∩ T) := by
        rw [← inter_union_distrib_left]; exact (inter_eq_left.mpr hX).symm
      conv_lhs => rw [this]
      exact card_union_le _ _
    have hXC : (X ∩ C).card ≤ C.card := card_le_card inter_subset_right
    have hboth : ¬ (p ∈ X ∧ q ∈ X) := by
      rintro ⟨h1, h2⟩
      have h3 : lst G (univ \ (C ∪ T)) c p ∪ lst G (univ \ (C ∪ T)) c q ⊆
          X.biUnion (lst G (univ \ (C ∪ T)) c) :=
        union_subset (subset_biUnion_of_mem _ h1) (subset_biUnion_of_mem _ h2)
      have h4 := card_le_card h3
      have h5 := card_union_add_card_inter (lst G (univ \ (C ∪ T)) c p) (lst G (univ \ (C ∪ T)) c q)
      rw [hsh p hpT q hqT hpq, card_empty] at h5
      have := h.lstT hG c hpT
      have := h.lstT hG c hqT
      have := card_le_card hsubT
      omega
    have hXT : (X ∩ T).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rw [mem_inter, hTe, mem_insert, mem_singleton] at ha hb
      rcases ha.2 with e | e <;> rcases hb.2 with e' | e'
      · exact e.trans e'.symm
      · exact absurd ⟨e ▸ ha.1, e' ▸ hb.1⟩ hboth
      · exact absurd ⟨e' ▸ hb.1, e ▸ ha.1⟩ hboth
      · exact e.trans e'.symm
    have hXCn : (X ∩ C).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, card_empty] at hXsplit
      obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < (X ∩ T).card)
      rw [mem_inter] at ht
      have := card_le_card (subset_biUnion_of_mem (lst G (univ \ (C ∪ T)) c) ht.1)
      have := hl3 t ht.2
      omega
    obtain ⟨u, hu⟩ := hXCn
    rw [mem_inter] at hu
    have e1 := card_le_card (subset_biUnion_of_mem (lst G (univ \ (C ∪ T)) c) hu.1)
    have e2 := h.lstC hG c hu.2
    have hXCe : X ∩ C = C := eq_of_subset_of_card_le inter_subset_right (by omega)
    have main : ∀ w ∈ C, lst G (univ \ (C ∪ T)) c w = X.biUnion (lst G (univ \ (C ∪ T)) c) := by
      intro w hw
      have hwX : w ∈ X := (mem_inter.mp (hXCe.symm ▸ hw)).1
      refine eq_of_subset_of_card_le (subset_biUnion_of_mem (lst G (univ \ (C ∪ T)) c) hwX) ?_
      have := h.lstC hG c hw
      omega
    refine ⟨fun w hw => ?_, fun w hw w' hw' => (main w hw).trans (main w' hw').symm⟩
    have := h.lstC hG c hw
    rw [main w hw] at this ⊢
    omega

lemma univ_pos (h : Core G C T) : 0 < (univ \ (univ \ (C ∪ T))).card := by
  rw [sdiff_sdiff_right_self]
  obtain ⟨u, hu⟩ := card_pos.mp (by have := h.c4; omega : 0 < C.card)
  exact card_pos.mpr ⟨u, by simp [hu]⟩

/-- The number of exterior neighbours of a core vertex. -/
lemma ext_card (hG : Host G) (h : Core G C T) {b : V} (hb : b ∈ C) :
    (nb G (univ \ (C ∪ T)) b).card + (C.card + T.card) = 10 := by
  obtain ⟨c, hc⟩ := hG.col (univ \ (C ∪ T)) h.univ_pos
  have h1 := (h.l27 hG hc).1 b hb
  have h2 := h.nbC hb
  have := (hG.tight (W := C ∪ T) (c := c) (i := b) (by omega)).1
  omega

/-- The main claim in Lemma 2.8. -/
lemma l28a (hG : Host G) (h : Core G C T) (hmax : ∀ v, (∀ u ∈ C, G.Adj v u) → v ∈ T) {u u0 : V}
    (hu : u ∉ C ∪ T) (hu0 : u0 ∈ C) (hadj : G.Adj u u0) :
    (nb G ((C ∪ T) ∪ (univ \ (C ∪ T)).filter fun w => (nb G (univ \ (C ∪ T)) w).card ≤ 7) u).card +
      (C.card + T.card) < 10 := by
  set H := univ \ (C ∪ T) with hH
  set E := H.filter fun w => (nb G H w).card ≤ 7 with hE
  by_contra hcon
  push Not at hcon
  have c4 := h.c4
  have t2 := h.t2
  obtain ⟨b, hb, hub⟩ : ∃ b ∈ C, ¬ G.Adj u b := by
    by_contra hc
    push Not at hc
    exact hu (mem_union_right _ (hmax u hc))
  have hPc : (nb G H b).card + (C.card + T.card) = 10 := h.ext_card hG hb
  set P := nb G H b with hP
  have huP : u ∉ P := fun h' => hub (mem_nb.mp h').2.symm
  have huH : u ∈ H := mem_sdiff.mpr ⟨mem_univ _, hu⟩
  set D := nb G E u \ P with hD
  have hDE : ∀ x ∈ D, x ∈ H ∧ (nb G H x).card ≤ 7 ∧ G.Adj u x ∧ x ∉ P := by
    intro x hx
    rw [hD, mem_sdiff, mem_nb, hE, mem_filter] at hx
    exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩
  have hbU : b ∈ C ∪ T := mem_union_left _ hb
  have hUR : ∀ x ∈ C ∪ T, x ∉ H \ D := fun x hx h' => (mem_sdiff.mp (mem_sdiff.mp h').1).2 hx
  have hPR : ∀ x ∈ P, x ∈ H \ D := fun x hx =>
    mem_sdiff.mpr ⟨nb_sub _ _ hx, fun h' => (hDE x h').2.2.2 hx⟩
  have huR : u ∈ H \ D := mem_sdiff.mpr ⟨huH, fun h' => (hDE u h').2.2.1.ne rfl⟩
  obtain ⟨c, hc, hcK⟩ := hG.addE6 (H \ D) (card_pos.mpr ⟨b, mem_sdiff.mpr ⟨mem_univ _, hUR b hbU⟩⟩)
    (st u P) (st_symm _ _) (st_irrefl huP) (insert u P)
    (by have := card_insert_le u P; omega) (by
      rintro a x (⟨h1, -⟩ | ⟨-, h1⟩)
      · rw [h1]; exact mem_insert_self _ _
      · exact mem_insert_of_mem h1) (by
      intro v hv
      by_cases h1 : v = u
      · refine hG.pay2 (K := st u P) (P \ nb G univ u) (nb G (C ∪ T) u ∪ D) ?_ ?_ ?_
        · intro w _ hw hnadj
          rw [h1, st_center huP] at hw
          exact mem_sdiff.mpr ⟨hw, fun h' => hnadj (h1 ▸ (mem_nb.mp h').2)⟩
        · intro w hw
          rcases mem_union.mp hw with h' | h'
          · rw [mem_nb] at h'
            exact ⟨hUR w h'.1, h1 ▸ h'.2⟩
          · exact ⟨fun h'' => (mem_sdiff.mp h'').2 h', h1 ▸ (hDE w h').2.2.1⟩
        · have a1 : nb G ((C ∪ T) ∪ E) u ⊆ (nb G (C ∪ T) u ∪ D) ∪ (P ∩ nb G univ u) := by
            intro x hx
            rw [mem_nb, mem_union] at hx
            rcases hx.1 with h' | h'
            · exact mem_union_left _ (mem_union_left _ (mem_nb.mpr ⟨h', hx.2⟩))
            · by_cases h3 : x ∈ P
              · exact mem_union_right _ (mem_inter.mpr ⟨h3, mem_nb.mpr ⟨mem_univ _, hx.2⟩⟩)
              · exact mem_union_left _ (mem_union_right _
                  (mem_sdiff.mpr ⟨mem_nb.mpr ⟨h', hx.2⟩, h3⟩))
          have a2 := card_le_card a1
          have a3 := card_union_le (nb G (C ∪ T) u ∪ D) (P ∩ nb G univ u)
          have a4 := card_sdiff_add_card_inter P (nb G univ u)
          omega
      · by_cases h2 : v ∈ P
        · refine hG.pay (K := st u P) {u} {b} ?_ ?_ (by simp)
          · intro w _ hw
            rw [st_leaf h1] at hw
            exact mem_singleton.mpr hw.1
          · intro w hw
            rw [mem_singleton.mp hw]
            exact ⟨hUR b hbU, (mem_nb.mp h2).2.symm⟩
        · refine hG.pay (K := st u P) ∅ ∅ ?_ (by simp) (by simp)
          intro w _ hw
          rw [st_leaf h1] at hw
          exact absurd hw.2 h2)
  -- restore `D`
  obtain ⟨c', k1, -, k3⟩ := greedy (G := G) (W := H \ D) (T := H) sdiff_subset (L := fun _ => univ)
    hc (fun _ _ => mem_univ _) (by
      intro v hv
      have hvD : v ∈ D := by
        by_contra h'
        rw [mem_sdiff] at hv
        exact hv.2 (mem_sdiff.mpr ⟨hv.1, h'⟩)
      have := (hDE v hvD).2.1
      rw [card_univ, Fintype.card_fin]
      omega)
  have h2 := (h.l27 hG k1).2 u0 hu0 b hb
  have h3 : c' u ∉ lst G H c' u0 := fun h' => mem_lst.mp h' u huH hadj.symm rfl
  change lst G H c' u0 = lst G H c' b at h2
  rw [h2, mem_lst] at h3
  push Not at h3
  obtain ⟨w, hwH, hbw, hcw⟩ := h3
  have hwP : w ∈ P := mem_nb.mpr ⟨hwH, hbw⟩
  rw [k3 w (hPR w hwP), k3 u huR] at hcw
  exact hcK u huR w (hPR w hwP) (Or.inl ⟨rfl, hwP⟩) hcw.symm

/-- Lemma 2.8 (2). -/
lemma l28_2 (hG : Host G) (h : Core G C T) (hmax : ∀ v, (∀ u ∈ C, G.Adj v u) → v ∈ T) {K : Finset V}
    (hK : Clq G K) (h5 : K.card = 5) (hKU : ¬ K ⊆ C ∪ T) (hKC : (K ∩ C).Nonempty) :
    (K ∩ (C ∪ T)).card ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hKC
  rw [mem_inter] at hx
  obtain ⟨w, hw, hwU⟩ := not_subset.mp hKU
  have hE : ∀ v ∈ K, v ∉ C ∪ T → (nb G (univ \ (C ∪ T)) v).card ≤ 7 := by
    intro v hv hvU
    have h1 := hG.deg v
    rw [nb_univ_split (C ∪ T) v] at h1
    have h2 : K ∩ (C ∪ T) ⊆ nb G (C ∪ T) v := by
      intro y hy
      rw [mem_inter] at hy
      exact mem_nb.mpr ⟨hy.2, hK v hv y hy.1 (by rintro rfl; exact hvU hy.2)⟩
    have := card_le_card h2
    omega
  have h1 := h.l28a hG hmax hwU hx.2 (hK w hw x hx.1 (by rintro rfl; exact hwU (mem_union_left _ hx.2)))
  have h2 : K.erase w ⊆ nb G ((C ∪ T) ∪ (univ \ (C ∪ T)).filter
      fun w => (nb G (univ \ (C ∪ T)) w).card ≤ 7) w := by
    intro y hy
    rw [mem_erase] at hy
    refine mem_nb.mpr ⟨?_, hK w hw y hy.2 hy.1.symm⟩
    by_cases hyU : y ∈ C ∪ T
    · exact mem_union_left _ hyU
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hyU⟩, hE y hy.2 hyU⟩)
  have h3 := card_le_card h2
  rw [card_erase_of_mem hw, h5] at h3
  have := h.c4
  have := h.t2
  omega

end Core

end BK

/- From B8.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp] lemma mem_fiveClass {K : Finset V} {v : V} :
    v ∈ fiveClass G K ↔ ∃ F, FiveReach G K F ∧ Five G F ∧ v ∈ F := by
  classical
  simp [fiveClass]

namespace FiveReach

lemma symm {A B : Finset V} (h : FiveReach G A B) : FiveReach G B A := by
  induction h with
  | refl => exact .refl
  | tail _ s ih =>
    exact (Relation.ReflTransGen.single ⟨s.2.1, s.1, by simpa only [inter_comm] using s.2.2⟩).trans ih

lemma class_eq {A B : Finset V} (h : FiveReach G A B) :
    fiveClass G A = fiveClass G B := by
  ext v
  simp only [mem_fiveClass]
  exact ⟨fun ⟨F, p, f, v⟩ => ⟨F, h.symm.trans p, f, v⟩,
    fun ⟨F, p, f, v⟩ => ⟨F, h.trans p, f, v⟩⟩

lemma subset_class {A B : Finset V} (h : FiveReach G A B) (hB : Five G B) :
    B ⊆ fiveClass G A := fun _ hv => mem_fiveClass.mpr ⟨B, h, hB, hv⟩

lemma closed {A B U : Finset V} (h : FiveReach G A B) (hA : A ⊆ U)
    (hU : ∀ K F, K ⊆ U → FiveStep G K F → F ⊆ U) : B ⊆ U := by
  induction h with
  | refl => exact hA
  | tail _ s ih => exact hU _ _ ih s

/-- Five-subsets of a clique are connected by single replacements. -/
lemma within_clique {Q A B : Finset V} (hQ : Clq G Q) (hA : Five G A) (hB : Five G B)
    (ha : A ⊆ Q) (hb : B ⊆ Q) : FiveReach G A B := by
  generalize hn : (B \ A).card = n
  induction n generalizing A with
  | zero =>
    have hs : B ⊆ A := by
      intro x hx
      by_contra h
      have := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hx, h⟩⟩
      omega
    have e := eq_of_subset_of_card_le hs (show A.card ≤ B.card by rw [hA.2, hB.2])
    subst B
    exact .refl
  | succ n ih =>
    obtain ⟨b, hbB, hbA⟩ := not_subset.mp (by
      intro h
      rw [sdiff_eq_empty_iff_subset.mpr h, card_empty] at hn
      omega)
    have hnsub : ¬ A ⊆ B := by
      intro h
      have e := eq_of_subset_of_card_le h (show B.card ≤ A.card by rw [hA.2, hB.2])
      exact hbA (e ▸ hbB)
    obtain ⟨a, haA, haB⟩ := not_subset.mp hnsub
    let F := insert b (A.erase a)
    have hf : F ⊆ Q := insert_subset (hb hbB) (erase_subset _ _ |>.trans ha)
    have hf5 : Five G F := ⟨hQ.sub hf, by
      dsimp [F]
      rw [card_insert_of_notMem (fun h => hbA (mem_of_mem_erase h)), card_erase_of_mem haA, hA.2]⟩
    have hs : A.erase a ⊆ A ∩ F := fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx, mem_insert_of_mem hx⟩
    have hs4 := card_le_card hs
    rw [card_erase_of_mem haA, hA.2] at hs4
    have e : B \ F = (B \ A).erase b := by
      ext x
      simp only [F, mem_sdiff, mem_insert, mem_erase]
      by_cases hx : x ∈ B <;> by_cases hxa : x = a <;> aesop
    have hbf : (B \ F).card = n := by
      rw [e, card_erase_of_mem (mem_sdiff.mpr ⟨hbB, hbA⟩), hn]
      omega
    exact (Relation.ReflTransGen.single ⟨hA, hf5, hs4⟩).trans (ih hf5 hf hbf)

end FiveReach

namespace Core

lemma tips_card_le_one {C T K : Finset V} (h : Core G C T) (hK : Clq G K) :
    (K ∩ T).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra hn
  obtain ⟨haK, haT⟩ := mem_inter.mp ha
  obtain ⟨hbK, hbT⟩ := mem_inter.mp hb
  exact h.hT a haT b hbT (hK a haK b hbK hn)

lemma clq_insert {C T : Finset V} (h : Core G C T) {t : V} (ht : t ∈ T) :
    Clq G (insert t C) :=
  h.hC.insert fun u hu _ => (h.hCT u hu t ht).symm

lemma within {C T A B : Finset V} (h : Core G C T) (hA : Five G A) (hB : Five G B)
    (ha : A ⊆ C ∪ T) (hb : B ⊆ C ∪ T) : FiveReach G A B := by
  obtain ⟨Q, hQC, hQ4⟩ := exists_subset_card_eq h.c4
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < T.card by have := h.t2; omega)
  have hqt : ∀ x ∈ T, Five G (insert x Q) := by
    intro x hx
    refine ⟨(h.clq_insert hx).sub (insert_subset_insert _ hQC), ?_⟩
    rw [card_insert_of_notMem (fun hq => Finset.disjoint_left.mp h.disj (hQC hq) hx), hQ4]
  have join : ∀ {K : Finset V}, Five G K → K ⊆ C ∪ T → FiveReach G K (insert t Q) := by
    intro K hk hku
    obtain ⟨p, hp, hkp⟩ : ∃ p ∈ T, K ⊆ insert p C := by
      rcases (K ∩ T).eq_empty_or_nonempty with he | ⟨p, hp⟩
      · refine ⟨t, ht, fun v hv => mem_insert_of_mem (mem_union.mp (hku hv) |>.resolve_right ?_)⟩
        intro hvt
        have hv' := mem_inter.mpr ⟨hv, hvt⟩
        rw [he] at hv'
        exact notMem_empty _ hv'
      · refine ⟨p, (mem_inter.mp hp).2, fun v hv => ?_⟩
        rcases mem_union.mp (hku hv) with hvc | hvt
        · exact mem_insert_of_mem hvc
        · exact mem_insert.mpr (Or.inl (card_le_one.mp (h.tips_card_le_one hk.1) v
            (mem_inter.mpr ⟨hv, hvt⟩) p hp))
    have h₁ := FiveReach.within_clique (h.clq_insert hp) hk (hqt p hp) hkp
      (insert_subset_insert _ hQC)
    have h₂ : Q ⊆ insert p Q ∩ insert t Q := fun _ hv =>
      mem_inter.mpr ⟨mem_insert_of_mem hv, mem_insert_of_mem hv⟩
    exact h₁.trans (Relation.ReflTransGen.single ⟨hqt p hp, hqt t ht, hQ4 ▸ card_le_card h₂⟩)
  exact (join hA ha).trans (join hB hb).symm

lemma closed_step {C T K F : Finset V} (hG : Host G) (h : Core G C T)
    (hmax : ∀ v, (∀ u ∈ C, G.Adj v u) → v ∈ T)
    (hK : K ⊆ C ∪ T) (hs : FiveStep G K F) : F ⊆ C ∪ T := by
  by_contra hf
  have hsub : K ∩ F ⊆ F ∩ (C ∪ T) := fun _ hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).2, hK (mem_inter.mp hx).1⟩
  have hfour := (hs.2.2).trans (card_le_card hsub)
  have hhit : (F ∩ C).Nonempty := by
    by_contra hh
    have hi : F ∩ (C ∪ T) ⊆ F ∩ T := by
      intro v hv
      rw [mem_inter, mem_union] at hv
      exact mem_inter.mpr ⟨hv.1, hv.2.resolve_left fun hc => hh ⟨v, mem_inter.mpr ⟨hv.1, hc⟩⟩⟩
    have := hfour.trans (card_le_card hi)
    have := h.tips_card_le_one hs.2.1.1
    omega
  have := h.l28_2 hG hmax hs.2.1.1 hs.2.1.2 hf hhit
  omega

end Core

/-- A clique of order at least five belongs to the class of each of its five-subsets. -/
lemma FiveReach.clique_subset_class {K Q : Finset V} (hK : Five G K)
    (hQ : Clq G Q) (hKQ : K ⊆ Q) : Q ⊆ fiveClass G K := by
  intro v hv
  by_cases hvK : v ∈ K
  · exact mem_fiveClass.mpr ⟨K, .refl, hK, hvK⟩
  · obtain ⟨u, hu⟩ := card_pos.mp (show 0 < K.card by rw [hK.2]; decide)
    let F := insert v (K.erase u)
    have hfq : F ⊆ Q := insert_subset hv ((erase_subset _ _).trans hKQ)
    have hf : Five G F := ⟨hQ.sub hfq, by
      dsimp [F]
      rw [card_insert_of_notMem (fun h => hvK (mem_of_mem_erase h)), card_erase_of_mem hu, hK.2]⟩
    exact (FiveReach.within_clique hQ hK hf hKQ hfq).subset_class hf (mem_insert_self _ _)

/-- Lemma 2.9: the shape of a class and its complete list of five-cliques. -/
lemma Host.l29 (hG : Host G) {K : Finset V} (hK : Five G K) :
    (Clq G (fiveClass G K) ∧ 5 ≤ (fiveClass G K).card ∧ (fiveClass G K).card ≤ 8 ∨
      ∃ C T, fiveClass G K = C ∪ T ∧ Core G C T ∧
        ∀ v, (∀ u ∈ C, G.Adj v u) → v ∈ T) ∧
    ∀ F, Five G F → (FiveReach G K F ↔ F ⊆ fiveClass G K) := by
  classical
  have hseed : K ⊆ fiveClass G K := FiveReach.subset_class .refl hK
  let candidates : Finset (Finset V) := univ.filter fun Q =>
    Clq G Q ∧ ∃ F ⊆ Q, Five G F ∧ FiveReach G K F
  have hcand : K ∈ candidates := mem_filter.mpr
    ⟨mem_univ _, hK.1, K, Subset.rfl, hK, .refl⟩
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image candidates Finset.card ⟨K, hcand⟩
  obtain ⟨hQq, A, hAQ, hA, hKA⟩ := (mem_filter.mp hQ).2
  have hQ5 : 5 ≤ Q.card := hA.2 ▸ card_le_card hAQ
  have hQU : Q ⊆ fiveClass G K := by
    rw [hKA.class_eq]
    exact FiveReach.clique_subset_class hA hQq hAQ
  by_cases hU : fiveClass G K ⊆ Q
  · have e := Subset.antisymm hU hQU
    refine ⟨Or.inl ⟨e.symm ▸ hQq, e.symm ▸ hQ5, e.symm ▸ hG.clq Q hQq⟩, ?_⟩
    intro F hF
    refine ⟨fun h => h.subset_class hF, fun h => ?_⟩
    exact hKA.trans (FiveReach.within_clique hQq hA hF hAQ (h.trans hU))
  · obtain ⟨F, F', hFQ, hFF, hF'Q⟩ : ∃ F F', F ⊆ Q ∧ FiveStep G F F' ∧ ¬ F' ⊆ Q := by
      by_contra hn
      push Not at hn
      apply hU
      intro v hv
      obtain ⟨F, hKF, _, hvF⟩ := mem_fiveClass.mp hv
      exact FiveReach.closed (hKA.symm.trans hKF) hAQ hn hvF
    obtain ⟨z, hzF', hzQ⟩ := not_subset.mp hF'Q
    have hb : F ∩ F' ⊆ nb G Q z := by
      intro x hx
      obtain ⟨hxF, hxF'⟩ := mem_inter.mp hx
      exact mem_nb.mpr ⟨hFQ hxF, hFF.2.1.1 z hzF' x hxF' (fun e => hzQ (e ▸ hFQ hxF))⟩
    have hn4 := hFF.2.2.trans (card_le_card hb)
    have hmiss : ¬ ∀ u ∈ Q, G.Adj z u := by
      intro ha
      have h' : insert z Q ∈ candidates := mem_filter.mpr
        ⟨mem_univ _, hQq.insert (fun u hu _ => ha u hu),
          A, hAQ.trans (subset_insert _ _), hA, hKA⟩
      have := hmax _ h'
      rw [card_insert_of_notMem hzQ] at this
      omega
    push Not at hmiss
    obtain ⟨a, haQ, haz⟩ := hmiss
    have h1 : (Q \ nb G Q z).card ≤ 1 := by
      by_contra hh
      have := hG.l21c hQq hzQ (by omega) (by omega)
      omega
    let C := Q.erase a
    have hcq : C ⊆ Q := erase_subset _ _
    have hc4 : 4 ≤ C.card := by rw [show C = Q.erase a from rfl, card_erase_of_mem haQ]; omega
    let T := univ.filter fun v => ∀ u ∈ C, G.Adj v u
    have ht_mem : ∀ v, v ∈ T ↔ ∀ u ∈ C, G.Adj v u := by simp [T]
    have hat : a ∈ T := (ht_mem a).2 fun u hu =>
      hQq a haQ u (hcq hu) (mem_erase.mp hu).1.symm
    have hzt : z ∈ T := (ht_mem z).2 fun u hu => by
      by_contra hzu
      have ha' : a ∈ Q \ nb G Q z := mem_sdiff.mpr ⟨haQ, by simpa [mem_nb, haQ] using haz⟩
      have hu' : u ∈ Q \ nb G Q z := mem_sdiff.mpr ⟨hcq hu, by simpa [mem_nb, hcq hu] using hzu⟩
      exact (mem_erase.mp hu).1 (card_le_one.mp h1 _ hu' _ ha')
    have hact : ∀ t ∈ T, ∀ u ∈ C, G.Adj t u := fun t ht => (ht_mem t).1 ht
    have ht2 : 2 ≤ T.card := by
      have h : {a, z} ⊆ T := by intro x hx; rcases eq_or_of_mem_pair hx with rfl | rfl; exacts [hat, hzt]
      have hh := card_le_card h
      rwa [card_pair (show a ≠ z from fun e => hzQ (e ▸ haQ))] at hh
    obtain ⟨J, hJC, hJ4⟩ := exists_subset_card_eq hc4
    have hj : ∀ t ∈ T, Five G (insert t J) := by
      intro t ht
      have hnt : t ∉ J := fun htj => (hact t ht t (hJC htj)).ne rfl
      exact ⟨(hQq.sub (hJC.trans hcq)).insert (fun u hu _ => hact t ht u (hJC hu)),
        by rw [card_insert_of_notMem hnt, hJ4]⟩
    have hjQ : insert a J ⊆ Q := insert_subset haQ (hJC.trans hcq)
    have hjreach : ∀ t ∈ T, FiveReach G K (insert t J) := by
      intro t ht
      have haReach := FiveReach.within_clique hQq hA (hj a hat) hAQ hjQ
      have hs : J ⊆ insert a J ∩ insert t J := fun _ hv =>
        mem_inter.mpr ⟨mem_insert_of_mem hv, mem_insert_of_mem hv⟩
      exact (hKA.trans haReach).trans (Relation.ReflTransGen.single
        ⟨hj a hat, hj t ht, hJ4 ▸ card_le_card hs⟩)
    have hind : ∀ p ∈ T, ∀ q ∈ T, ¬ G.Adj p q := by
      intro p hp q hq hpq
      have hnpc : p ∉ C := fun h => (hact p hp p h).ne rfl
      have hnqc : q ∉ C := fun h => (hact q hq q h).ne rfl
      have hpq' : p ≠ q := hpq.ne
      have hcl : Clq G (insert p (insert q C)) :=
        ((hQq.sub hcq).insert (fun u hu _ => hact q hq u hu)).insert (by
          intro u hu _
          rcases mem_insert.mp hu with rfl | hu
          · exact hpq
          · exact hact p hp u hu)
      have hsPQ : insert p J ⊆ insert p (insert q C) :=
        insert_subset_insert _ (hJC.trans (subset_insert _ _))
      have hM := hmax _ (mem_filter.mpr ⟨mem_univ _, hcl, _, hsPQ, hj p hp, hjreach p hp⟩)
      rw [card_insert_of_notMem (by simp [hpq', hnpc]), card_insert_of_notMem hnqc,
        show C = Q.erase a from rfl, card_erase_of_mem haQ] at hM
      omega
    obtain ⟨I, hIC, hI3⟩ := exists_subset_card_eq (show 3 ≤ C.card by omega)
    have hdis : Disjoint C T := Finset.disjoint_left.mpr fun u hu ht => (hact u ht u hu).ne rfl
    have hcom : ∀ p ∈ (C ∪ T) \ I, ∀ u ∈ I, G.Adj p u := by
      intro p hp u hu
      obtain ⟨hp, hpi⟩ := mem_sdiff.mp hp
      rcases mem_union.mp hp with hpc | hpt
      · exact hQq p (hcq hpc) u (hcq (hIC hu)) (fun e => hpi (e ▸ hu))
      · exact hact p hpt u (hIC hu)
    have h5 := hG.l25 (hQq.sub (hIC.trans hcq)) hI3 hcom
    have hsum := card_sdiff_add_card_eq_card (hIC.trans (subset_union_left (s₂ := T)))
    rw [card_union_of_disjoint hdis, hI3] at hsum
    have hcore : Core G C T :=
      (BK.Core.mk (hQq.sub hcq) (hc4) (hind) (ht2) (fun u hu t ht => (hact t ht u hu).symm) (by omega))
    have htmax : ∀ v, (∀ u ∈ C, G.Adj v u) → v ∈ T := fun v => (ht_mem v).2
    have huv : fiveClass G K = C ∪ T := by
      apply Subset.antisymm
      · intro v hv
        obtain ⟨B, hKB, _, hvB⟩ := mem_fiveClass.mp hv
        have hQa : Q ⊆ C ∪ T := by
          intro u hu
          by_cases he : u = a
          · exact mem_union_right _ (he.symm ▸ hat)
          · exact mem_union_left _ (mem_erase.mpr ⟨he, hu⟩)
        exact FiveReach.closed (hKA.symm.trans hKB) (hAQ.trans hQa)
          (fun _ _ => hcore.closed_step hG htmax) hvB
      · intro v hv
        rcases mem_union.mp hv with hc | ht
        · exact hQU (hcq hc)
        · exact (hjreach v ht).subset_class (hj v ht) (mem_insert_self _ _)
    refine ⟨Or.inr ⟨C, T, huv, hcore, htmax⟩, fun B hB => ⟨fun h => h.subset_class hB, ?_⟩⟩
    intro hBsub
    have hjsub : insert a J ⊆ C ∪ T := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_union_right _ hat
      · exact mem_union_left _ (hJC hv)
    exact (hjreach a hat).trans (hcore.within (hj a hat) hB hjsub (huv ▸ hBsub))

lemma Host.class_card (hG : Host G) {K : Finset V} (hK : Five G K) :
    (fiveClass G K).card ≤ 8 := by
  rcases (hG.l29 hK).1 with h | ⟨C, T, e, h, _⟩
  · exact h.2.2
  · rw [e, h.card]
    exact h.s8

lemma Host.reach_of_class_subset (hG : Host G) {K F : Finset V} (hK : Five G K)
    (hF : Five G F) (hf : F ⊆ fiveClass G K) : FiveReach G K F :=
  ((hG.l29 hK).2 F hF).2 hf

namespace SpecialPair

end SpecialPair

end BK

/- From B9.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

@[simp] lemma mem_inducedEdges {Y : Finset V} {a b : V} :
    s(a, b) ∈ inducedEdges G Y ↔ G.Adj a b ∧ a ∈ Y ∧ b ∈ Y := by
  simp [inducedEdges, Finset.mem_sym2_iff, Sym2.mem_iff]

lemma inducedEdges_mono {Y Z : Finset V} (h : Y ⊆ Z) : inducedEdges G Y ⊆ inducedEdges G Z := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, haY, hbY⟩ := mem_inducedEdges.mp he
    exact mem_inducedEdges.mpr ⟨ha, h haY, h hbY⟩

lemma edgeCount_clique {Y : Finset V} (hY : Clq G Y) :
    edgeCount G Y = Y.card.choose 2 := by
  let hi : G.induce (↑Y : Set V) ≃g (⊤ : SimpleGraph (↑Y : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        change (⊤ : SimpleGraph (↑Y : Set V)).Adj a b ↔ G.Adj a.val b.val
        rw [SimpleGraph.top_adj]
        exact ⟨fun h => hY a a.property b b.property (fun e => h (Subtype.ext e)),
          fun h e => h.ne (congrArg Subtype.val e)⟩ }
  unfold edgeCount inducedEdges
  rw [← SimpleGraph.filter_edgeFinset_toFinset_subset,
    SimpleGraph.card_filter_edgeFinset_toFinset_subset, hi.card_edgeFinset_eq,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  change (Fintype.card ↥Y).choose 2 = Y.card.choose 2
  rw [Fintype.card_coe]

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

@[simp] lemma mem_covered {P : Finset (Finset V)} {x : V} :
    x ∈ covered P ↔ ∃ Q ∈ P, x ∈ Q := by
  simp [covered]

lemma covered_mono {P Q : Finset (Finset V)} (h : P ⊆ Q) : covered P ⊆ covered Q := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_covered.mp hx
  exact mem_covered.mpr ⟨B, h hB, hxB⟩

lemma Packing.mono_set {Y Z : Finset V} {P : Finset (Finset V)}
    (h : Packing G Y P) (hYZ : Y ⊆ Z) : Packing G Z P :=
  (BK.Packing.mk (h.blocks) (fun Q hQ => (h.inside Q hQ).trans hYZ) (h.disjoint))

lemma Packing.sub {Y : Finset V} {P Q : Finset (Finset V)} (h : Packing G Y P)
    (hQP : Q ⊆ P) : Packing G Y Q :=
  (BK.Packing.mk (fun B hB => h.blocks B (hQP hB)) (fun B hB => h.inside B (hQP hB)) (fun B hB C hC => h.disjoint B (hQP hB) C (hQP hC)))

lemma Packing.covered_subset {Y : Finset V} {P : Finset (Finset V)} (h : Packing G Y P) :
    covered P ⊆ Y := by
  intro x hx
  obtain ⟨Q, hQ, hxQ⟩ := mem_covered.mp hx
  exact h.inside Q hQ hxQ

@[simp] lemma mem_packings {Y : Finset V} {P : Finset (Finset V)} :
    P ∈ packings G Y ↔ Packing G Y P := by simp [packings]

lemma packValue_le_alpha {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G Y P) : packValue G Y P ≤ alpha G Y :=
  le_sup (f := packValue G Y) (mem_packings.mpr hP)

lemma exists_maximizingPacking (Y : Finset V) :
    ∃ P, Packing G Y P ∧ packValue G Y P = alpha G Y := by
  have he : Packing G Y ∅ := (BK.Packing.mk (by simp) (by simp) (by simp))
  obtain ⟨P, hP, hmax⟩ := exists_max_image (packings G Y) (packValue G Y)
    ⟨∅, mem_packings.mpr he⟩
  exact ⟨P, mem_packings.mp hP, le_antisymm (le_sup hP) (Finset.sup_le hmax)⟩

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
        mem_erase.mpr ⟨fun e => hdx B hB (e ▸ hv), hP.inside B (mem_of_mem_erase hB) hv⟩) ((hP.sub (erase_subset _ _)).disjoint))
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

/-- Any selection of blocks can be dropped without improving the value. -/
def Feasible (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (P : Finset (Finset V)) : Prop :=
  Packing G Y P ∧ ∀ S ⊆ P, packValue G Y S ≤ packValue G Y P

lemma feasible_of_maximizing {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G Y P) (hmax : packValue G Y P = alpha G Y) : Feasible G Y P :=
  ⟨hP, fun S hS => by rw [hmax]; exact packValue_le_alpha (hP.sub hS)⟩

private lemma unpacked_anti {Y : Finset V} {P Q : Finset (Finset V)} (h : P ⊆ Q) :
    unpacked Y Q ⊆ unpacked Y P := fun _ hx =>
  mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hh => (mem_sdiff.mp hx).2 (covered_mono h hh)⟩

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

/-- A pack in a feasible packing meets no other four-clique. -/
lemma Feasible.pack_isolated {Y : Finset V} {P : Finset (Finset V)} (hP : Feasible G Y P)
    {B Q : Finset V} (hB : B ∈ P) (hQ : Pack G Q) (hQY : Q ⊆ Y) (hne : Q ≠ B) :
    Disjoint B Q := by
  by_contra hi
  let S := P.filter fun A => (A ∩ Q).Nonempty
  let Y' := unpacked Y (P \ S)
  let I := S.biUnion (inducedEdges G)
  let C := inducedEdges G Q \ (I ∪ inducedEdges G (unpacked Q P))
  have hsP : S ⊆ P := filter_subset _ _
  have hs : S.Nonempty := by
    refine ⟨B, mem_filter.mpr ⟨hB, ?_⟩⟩
    rwa [← not_disjoint_iff_nonempty_inter]
  have hneQ : Q ∉ P := fun h => hi (hP.1.disjoint B hB Q h hne.symm)
  have hQY' : Q ⊆ Y' := by
    intro v hv
    refine mem_sdiff.mpr ⟨hQY hv, fun h => ?_⟩
    obtain ⟨A, hA, hvA⟩ := mem_covered.mp h
    obtain ⟨hAP, haS⟩ := mem_sdiff.mp hA
    exact haS (mem_filter.mpr ⟨hAP, ⟨v, mem_inter.mpr ⟨hvA, hv⟩⟩⟩)
  have hAY' : ∀ A ∈ S, A ⊆ Y' := by
    intro A hA v hv
    refine mem_sdiff.mpr ⟨hP.1.inside A (hsP hA) hv, fun h => ?_⟩
    obtain ⟨E, hE, hvE⟩ := mem_covered.mp h
    obtain ⟨hEP, hnE⟩ := mem_sdiff.mp hE
    exact Finset.disjoint_left.mp (hP.1.disjoint A (hsP hA) E hEP (fun e => hnE (e ▸ hA))) hv hvE
  have hI : I ⊆ inducedEdges G Y' \ inducedEdges G (unpacked Y P) := by
    intro e he
    obtain ⟨A, hA, heA⟩ := mem_biUnion.mp he
    refine mem_sdiff.mpr ⟨inducedEdges_mono (hAY' A hA) heA, fun hn => ?_⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact (mem_sdiff.mp (mem_inducedEdges.mp hn).2.1).2
        (mem_covered.mpr ⟨A, hsP hA, (mem_inducedEdges.mp heA).2.1⟩)
  have hC : C ⊆ inducedEdges G Y' \ inducedEdges G (unpacked Y P) := by
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨inducedEdges_mono hQY' he, fun hv => hn (mem_union_right _ ?_)⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp he
      obtain ⟨_, ha', hb'⟩ := mem_inducedEdges.mp hv
      exact mem_inducedEdges.mpr ⟨hab, mem_sdiff.mpr ⟨ha, (mem_sdiff.mp ha').2⟩,
        mem_sdiff.mpr ⟨hb, (mem_sdiff.mp hb').2⟩⟩
  have hdIC : Disjoint I C := Finset.disjoint_left.mpr fun _ he hf =>
    (mem_sdiff.mp hf).2 (mem_union_left _ he)
  have hub := (card_le_card (union_subset hI hC)).trans (hP.drop_loss hsP)
  rw [card_union_of_disjoint hdIC, show I.card = 6 * S.card from card_internal S (hP.1.sub hsP)] at hub
  have hlimit : C.card ≤ S.card := by omega
  let J := S.biUnion (fun A => inducedEdges G (A ∩ Q))
  have heC : C = inducedEdges G Q \ (J ∪ inducedEdges G (unpacked Q P)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hJI : J ⊆ I := by
        intro e he
        obtain ⟨A, ha, heA⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨A, ha, inducedEdges_mono inter_subset_left heA⟩
      constructor
      · intro he
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1, fun hf =>
          (mem_sdiff.mp he).2 (union_subset_union hJI Subset.rfl hf)⟩
      · intro he
        obtain ⟨hQe, he⟩ := mem_sdiff.mp he
        refine mem_sdiff.mpr ⟨hQe, fun hh => ?_⟩
        obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp hQe
        rcases mem_union.mp hh with hh | hh
        · obtain ⟨A, hA, hAe⟩ := mem_biUnion.mp hh
          obtain ⟨_, haA, hbA⟩ := mem_inducedEdges.mp hAe
          exact he (mem_union_left _ (mem_biUnion.mpr ⟨A, hA,
            mem_inducedEdges.mpr ⟨hab, mem_inter.mpr ⟨haA, ha⟩, mem_inter.mpr ⟨hbA, hb⟩⟩⟩))
        · exact he (mem_union_right _ hh)
  have hsub : J ∪ inducedEdges G (unpacked Q P) ⊆ inducedEdges G Q := by
    apply union_subset _ (inducedEdges_mono sdiff_subset)
    intro e he
    obtain ⟨A, _, hAe⟩ := mem_biUnion.mp he
    exact inducedEdges_mono inter_subset_right hAe
  have hcnt := card_sdiff_add_card_eq_card hsub
  rw [← heC, show (inducedEdges G Q).card = 6 by
    change edgeCount G Q = 6
    rw [edgeCount_clique hQ.1, hQ.2]; decide] at hcnt
  have hcross := card_union_le J (inducedEdges G (unpacked Q P))
  have hJ := card_biUnion_le (s := S) (t := fun A => inducedEdges G (A ∩ Q))
  change J.card ≤ _ at hJ
  have hV : ∑ A ∈ S, (A ∩ Q).card = (covered P ∩ Q).card := by
    have he : S.biUnion (fun A => A ∩ Q) = covered P ∩ Q := by
      ext v
      simp only [mem_biUnion, mem_inter, mem_covered]
      constructor
      · rintro ⟨A, ha, hvA, hvQ⟩
        exact ⟨⟨A, hsP ha, hvA⟩, hvQ⟩
      · rintro ⟨⟨A, ha, hvA⟩, hvQ⟩
        exact ⟨A, mem_filter.mpr ⟨ha, ⟨v, mem_inter.mpr ⟨hvA, hvQ⟩⟩⟩, hvA, hvQ⟩
    rw [← he, card_biUnion]
    intro A hA E hE hne
    exact (hP.1.disjoint A (hsP hA) E (hsP hE) hne).mono inter_subset_left inter_subset_left
  have hweight : ∀ A ∈ S, 2 * (inducedEdges G (A ∩ Q)).card + 3 ≤ 3 * (A ∩ Q).card := by
    intro A hA
    have hlo := card_pos.mpr (mem_filter.mp hA).2
    have hhi : (A ∩ Q).card ≤ 3 := by
      have hs := card_le_card (inter_subset_right (s₁ := A) (s₂ := Q))
      by_contra hn
      have he := eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := Q))
        (show Q.card ≤ (A ∩ Q).card by have := hQ.2; omega)
      have hQA : Q ⊆ A := he ▸ inter_subset_left
      have hc := (hP.1.blocks A (hsP hA)).2
      have e := eq_of_subset_of_card_le hQA (show A.card ≤ Q.card by rw [hc, hQ.2])
      exact hneQ (e.symm ▸ hsP hA)
    change 2 * edgeCount G (A ∩ Q) + 3 ≤ _
    rw [edgeCount_clique (hQ.1.sub inter_subset_right)]
    interval_cases n : (A ∩ Q).card <;> decide
  have hweighted := sum_le_sum hweight
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const_nat (fun _ _ => rfl), hV] at hweighted
  have hunpacked : 2 * (inducedEdges G (unpacked Q P)).card ≤ 3 * (unpacked Q P).card := by
    change 2 * edgeCount G (unpacked Q P) ≤ _
    rw [edgeCount_clique (hQ.1.sub (show unpacked Q P ⊆ Q from sdiff_subset))]
    have hh := card_le_card (sdiff_subset (s := Q) (t := covered P))
    rw [hQ.2] at hh
    change (unpacked Q P).card ≤ 4 at hh
    interval_cases n : (unpacked Q P).card <;> decide
  have ht := card_sdiff_add_card_inter Q (covered P)
  rw [inter_comm Q, hQ.2] at ht
  change (unpacked Q P).card + _ = _ at ht
  have := card_pos.mpr hs
  omega

private lemma Packing.union_of_compatible {Y : Finset V} {P Q : Finset (Finset V)}
    (hP : Packing G Y P) (hQ : Packing G Y Q)
    (h : ∀ A ∈ P, ∀ B ∈ Q, A ≠ B → Disjoint A B) : Packing G Y (P ∪ Q) := by
  refine (BK.Packing.mk (fun A hA => (mem_union.mp hA).elim (hP.blocks A) (hQ.blocks A)) (fun A hA => (mem_union.mp hA).elim (hP.inside A) (hQ.inside A)) (?_))
  intro A hA B hB hAB
  rcases mem_union.mp hA with ha | ha <;> rcases mem_union.mp hB with hb | hb
  · exact hP.disjoint A ha B hb hAB
  · exact h A ha B hb hAB
  · exact (h B hb A ha hAB.symm).symm
  · exact hQ.disjoint A ha B hb hAB

private lemma compatible_gain {Y : Finset V} {P Q : Finset (Finset V)} (hQ : Feasible G Y Q) :
    packValue G Y P ≤ packValue G Y (P ∪ Q) := by
  let S := Q \ P
  have hs : S ⊆ Q := sdiff_subset
  have haux : P ∪ S = P ∪ Q := by
    ext A
    simp only [S, mem_union, mem_sdiff]
    tauto
  have hfree : unpacked Y P ⊆ unpacked Y (Q \ S) := by
    apply unpacked_anti
    intro A hA
    by_contra hn
    exact (mem_sdiff.mp hA).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hA).1, hn⟩)
  have h := card_le_card (edge_subtract_mono (G := G) hfree (covered S))
  rw [← sdiff_unpacked, ← unpacked_without hs, haux] at h
  have hh := h.trans (hQ.drop_loss hs)
  have hdiff := card_sdiff_add_card_eq_card (inducedEdges_mono (G := G)
    (unpacked_anti (Y := Y) (subset_union_left (s₁ := P) (s₂ := Q))))
  change (inducedEdges G (unpacked Y P) \ inducedEdges G (unpacked Y (P ∪ Q))).card +
    (inducedEdges G (unpacked Y (P ∪ Q))).card = (inducedEdges G (unpacked Y P)).card at hdiff
  have hsize := card_sdiff_add_card_inter Q P
  have hsize' := card_union_add_card_inter P Q
  rw [inter_comm P Q] at hsize'
  change S.card + _ = _ at hsize
  unfold packValue edgeCount
  omega

/-- The inclusion greatest maximizing packing, which also contains every feasible packing. -/
lemma exists_greatestPacking (Y : Finset V) :
    ∃ R, Packing G Y R ∧ packValue G Y R = alpha G Y ∧
      ∀ Q, Feasible G Y Q → Q ⊆ R := by
  let M := (packings G Y).filter fun P => packValue G Y P = alpha G Y
  obtain ⟨P, hp, he⟩ := exists_maximizingPacking (G := G) Y
  obtain ⟨R, hr, hmax⟩ := exists_max_image M Finset.card
    ⟨P, mem_filter.mpr ⟨mem_packings.mpr hp, he⟩⟩
  obtain ⟨hr, hre⟩ := mem_filter.mp hr
  have hR := mem_packings.mp hr
  refine ⟨R, hR, hre, fun Q hQ => ?_⟩
  have hPQ : Packing G Y (R ∪ Q) := hR.union_of_compatible hQ.1
    (fun A hA B hB hn => (feasible_of_maximizing hR hre).pack_isolated hA
      (hQ.1.blocks B hB) (hQ.1.inside B hB) hn.symm)
  have hval := compatible_gain hQ (P := R)
  rw [hre] at hval
  have hU := hmax (R ∪ Q)
    (mem_filter.mpr ⟨mem_packings.mpr hPQ, le_antisymm (packValue_le_alpha hPQ) hval⟩)
  have heq := eq_of_subset_of_card_le (subset_union_left (s₁ := R) (s₂ := Q)) hU
  exact heq ▸ subset_union_right

/-- The red packs indexed by the vertex set on which the potential is evaluated. -/
def red (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : Finset (Finset V) :=
  Classical.choose (exists_greatestPacking (G := G) Y)

def ordinary (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :=
  unpacked Y (red G Y)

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

/-- Deleting any set of ordinary vertices preserves the red packs and adds
exactly those red in the remaining ordinary graph. -/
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

/-- The marginal identity before replacing the excess potential by the
number of tree components in the remaining ordinary graph. -/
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

/-- No edge joins the two vertex sets. -/
def Anticomplete (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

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
  have hu : Packing G A U := (BK.Packing.mk ((hr.sub (filter_subset _ _)).blocks) (fun C hc => (mem_filter.mp hc).2) ((hr.sub (filter_subset _ _)).disjoint))
  have hw : Packing G B W := (BK.Packing.mk ((hr.sub (filter_subset _ _)).blocks) (fun C hc => (mem_filter.mp hc).2) ((hr.sub (filter_subset _ _)).disjoint))
  have hrUW : U ∪ W = R := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro C hc
    rcases clq_split hd ha (hr.inside C hc) (hr.blocks C hc).1 with hC | hC
    · exact mem_union_left _ (mem_filter.mpr ⟨hc, hC⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc, hC⟩)
  rw [← hg, ← hrUW, (packValue_union_sep hd ha hu hw).2]
  exact Nat.add_le_add (packValue_le_alpha hu) (packValue_le_alpha hw)

/-- A nonempty induced graph is connected if it has no anticomplete cut. -/
def ConnectedOn (G : SimpleGraph V) (Y : Finset V) : Prop :=
  Y.Nonempty ∧ ∀ A ⊆ Y, A.Nonempty → A ≠ Y → ¬ Anticomplete G A (Y \ A)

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

/-- The simple quotient of the contraction. The cardinal of the original
cross-edge set retains the multiplicities suppressed in this quotient. -/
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

/-- The edge-count characterization of a tree of four-cliques. In a
connected contraction, the edge count including multiplicities is one
less than the number of blocks precisely for a tree with single edges. -/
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

/-- Lemma 3.2, first assertion. A critical subgraph may use only some of the
ambient edges, but all of its vertices are ordinary. -/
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

/- From B10.lean. -/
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

/-- Lemma 3.4(1). A vacancy with four contacts has an alternative at every
other member, and its four contacts are an isolated red pack. -/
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

/- From B11.lean. -/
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

private lemma five_class_of_common_pack {F K Q : Finset V} (hF : Five G F) (hK : Five G K)
    (hQ : Pack G Q) (hf : Q ⊆ F) (hk : Q ⊆ K) : fiveClass G F = fiveClass G K :=
  FiveReach.class_eq (.single ⟨hF, hK, hQ.2 ▸ card_le_card
    (show Q ⊆ F ∩ K from fun _ hx => mem_inter.mpr ⟨hf hx, hk hx⟩)⟩)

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

private lemma incidence_iff_block {s : State G} {v : V} {C : Finset V}
    (hv : v ∈ s.vacancies) :
    Incidence (G := G) s.left v C ↔
      ∃ Q ⊆ s.left, Pack G Q ∧ (∀ x ∈ Q, G.Adj v x) ∧ fiveClass G (insert v Q) = C := by
  constructor
  · rintro ⟨F, hFD, hF, hFC⟩
    have hvF := completion_contains hF hFD
    exact ⟨F.erase v, completion_erase_subset hFD, hF.erase_pack hvF,
      fun x hx => hF.1 v hvF x (mem_of_mem_erase hx) (mem_erase.mp hx).1.symm,
      (insert_erase hvF).symm ▸ hFC⟩
  · rintro ⟨Q, hQY, hQ, ha, hc⟩
    exact ⟨insert v Q, insert_subset_insert v hQY, hQ.extend (fun h => vacancy_not_left hv (hQY h)) ha, hc⟩

private lemma contacts_le {s : State G} (hG : Host G) (v : V) :
    (nb G s.left v).card + (nb G s.right v).card ≤ 9 := by
  have hd := s.sepSides.mono (nb_sub (G := G) s.left v) (nb_sub (G := G) s.right v)
  rw [← card_union_of_disjoint hd]
  exact (card_le_card (union_subset (nb_mono (subset_univ _) _) (nb_mono (subset_univ _) _))).trans
    (hG.deg v)

private lemma all_neighbors_of_contacts {A B : Finset V} (hG : Host G) (hd : Disjoint A B)
    {v : V} (h : 9 ≤ (nb G A v).card + (nb G B v).card) {x : V} (hx : G.Adj v x) :
    x ∈ A ∪ B := by
  have hd' := hd.mono (nb_sub (G := G) A v) (nb_sub (G := G) B v)
  have hu : nb G A v ∪ nb G B v ⊆ nb G univ v :=
    union_subset (nb_mono (subset_univ _) _) (nb_mono (subset_univ _) _)
  have he := eq_of_subset_of_card_le hu (by rw [card_union_of_disjoint hd']; exact (hG.deg v).trans h)
  have hx' : x ∈ nb G A v ∪ nb G B v := he ▸ mem_nb.mpr ⟨mem_univ _, hx⟩
  exact mem_union.mpr ((mem_union.mp hx').imp (fun h => (mem_nb.mp h).1) (fun h => (mem_nb.mp h).1))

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

/-- Lemma 3.5. A vacant member of the class completes every pack with that label. -/
lemma l35 {s : State G} (hG : Host G) (hs : s.Primary) {v : V} {Q U : Finset V}
    (hv : v ∈ s.vacancies) (hQ : LabelledPack (G := G) s.left Q U) (hvU : v ∈ U) :
    (∀ x ∈ Q, G.Adj v x) ∧ Incidence (G := G) s.left v U := by
  obtain ⟨hQY, hQ, F, hF, hQF, rfl⟩ := hQ
  have hvQ : v ∉ Q := fun h => vacancy_not_left hv (hQY h)
  have hQU := hQF.trans (FiveReach.subset_class .refl hF)
  suffices ha : ∀ x ∈ Q, G.Adj v x by
    have hf := hQ.extend hvQ ha
    exact ⟨ha, (incidence_iff_block hv).mpr
      ⟨Q, hQY, hQ, ha, five_class_of_common_pack hf hF hQ (subset_insert _ _) hQF⟩⟩
  rcases (hG.l29 hF).1 with ⟨hcl, -⟩ | ⟨C, T, hU, hcore, hmax⟩
  · exact fun x hx => hcl v hvU x (hQU hx) (fun e => hvQ (e ▸ hx))
  rw [hU] at hvU hQU
  by_contra hn
  push Not at hn
  obtain ⟨x, hx, hmiss⟩ := hn
  have hvT : v ∈ T := by
    rcases mem_union.mp hvU with hc | ht
    · exact False.elim (hmiss (hcore.u v hc x (hQU hx) (fun e => hvQ (e.symm ▸ hx))))
    · exact ht
  have hxT : x ∈ T := by
    rcases mem_union.mp (hQU hx) with hc | ht
    · exact False.elim (hmiss (hcore.hCT x hc v hvT).symm)
    · exact ht
  have hC : Q.erase x ⊆ C := by
    intro a ha
    rcases mem_union.mp (hQU (mem_of_mem_erase ha)) with hc | ht
    · exact hc
    · exact False.elim (hcore.hT a ht x hxT
        (hQ.1 a (mem_of_mem_erase ha) x hx (mem_erase.mp ha).1))
  have hnQ : Q.erase x ⊆ nb G s.left v := by
    intro a ha
    exact mem_nb.mpr ⟨hQY (mem_of_mem_erase ha), (hcore.hCT a (hC ha) v hvT).symm⟩
  have h3 : (Q.erase x).card = 3 := by rw [card_erase_of_mem hx, hQ.2]
  have hL := vacancy_contacts_left hs hv
  have hR := vacancy_contacts_right hs hv
  have hLR := contacts_le hG v (s := s)
  by_cases h4 : (nb G s.left v).card = 4
  · have hp : Pack G (nb G s.left v) := ⟨hL.2 h4, h4⟩
    have hf := hp.extend (fun ha => vacancy_not_left hv (nb_sub _ _ ha)) (fun a ha => (mem_nb.mp ha).2)
    have hr := (l34_four hG hs hv hf (insert_subset_insert v (nb_sub _ _)) h4).2.1
    rw [erase_insert (fun ha => vacancy_not_left hv (nb_sub _ _ ha))] at hr
    have hne : Q ≠ nb G s.left v := fun e => hmiss (mem_nb.mp (e ▸ hx)).2
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (Q.erase x).card by omega)
    exact Finset.disjoint_left.mp (red_isolated hr hQ hQY hne) (hnQ ha) (mem_of_mem_erase ha)
  · have h5 : 5 ≤ (nb G s.left v).card := by omega
    have hop := opposite_block hG hs hv h5
    obtain ⟨z, hz, hzQ⟩ : ∃ z ∈ C, z ∉ Q := by
      by_contra h
      push Not at h
      have hc : C ⊆ Q.erase x := fun a ha => mem_erase.mpr
        ⟨fun e => Finset.disjoint_left.mp hcore.disj ha (e ▸ hxT), h a ha⟩
      have := card_le_card hc
      have := hcore.c4
      omega
    have hzL : z ∉ s.left := by
      intro hzL
      have hf := hQ.extend hzQ (fun a ha => hcore.u z hz a (hQU ha) (fun e => hzQ (e ▸ ha)))
      exact s.freeLeft _ (insert_subset hzL hQY) hf
    have hvz := (hcore.hCT z hz v hvT).symm
    have hzR := (mem_union.mp (all_neighbors_of_contacts hG s.sepSides (by dsimp only [State.left, State.right] at *; omega) hvz)).resolve_left hzL
    let R := nb G s.right v
    have hzN : z ∈ R := mem_nb.mpr ⟨hzR, hvz⟩
    have hvR : v ∉ R := fun h => (mem_nb.mp h).2.ne rfl
    have hf := hop.2.1.extend hvR (fun a ha => (mem_nb.mp ha).2)
    have hi : 1 < (insert v R ∩ (C ∪ T)).card := by
      have hsub : {v, z} ⊆ insert v R ∩ (C ∪ T) := by
        intro a ha
        rcases eq_or_of_mem_pair ha with rfl | rfl
        · exact mem_inter.mpr ⟨mem_insert_self _ _, hvU⟩
        · exact mem_inter.mpr ⟨mem_insert_of_mem hzN, mem_union_left _ hz⟩
      have hc := card_le_card hsub
      rw [card_pair hvz.ne] at hc
      omega
    have hsub : insert v R ⊆ C ∪ T := by
      by_contra h
      have hb := hcore.l28_2 hG hmax hf.1 hf.2 h ⟨z, mem_inter.mpr ⟨mem_insert_of_mem hzN, hz⟩⟩
      change (insert v R ∩ (C ∪ T)).card ≤ 1 at hb
      omega
    have hd : Disjoint Q (insert v R) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rcases mem_insert.mp hb with rfl | hb
      · exact hvQ ha
      · exact Finset.disjoint_left.mp s.sepSides (hQY ha) (nb_sub _ _ hb)
    have hc := card_le_card (union_subset hQU hsub)
    rw [← hU, card_union_of_disjoint hd, hQ.2, hf.2] at hc
    have := hG.class_card hF
    omega

lemma incidence_iff_present {s : State G} (hG : Host G) (hs : s.Primary)
    {v : V} {C : Finset V} (hv : v ∈ s.vacancies) :
    Incidence (G := G) s.left v C ↔ Present (G := G) s.left C ∧ v ∈ C := by
  constructor
  · rintro ⟨F, hFD, hF, rfl⟩
    have hvF := completion_contains hF hFD
    exact ⟨⟨F.erase v, completion_erase_subset hFD, hF.erase_pack hvF,
      F, hF, erase_subset _ _, rfl⟩, FiveReach.subset_class .refl hF hvF⟩
  · rintro ⟨⟨Q, hQ⟩, h⟩
    exact (l35 hG hs hv hQ h).2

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

/-- A split of the graph left after deleting two vertices. -/
structure PairSeparation (J : SimpleGraph V) (S : Finset V) (u v : V) (E D : Finset V) : Prop where
  ne : u ≠ v
  hu : u ∈ S
  hv : v ∈ S
  left_ne : E.Nonempty
  right_ne : D.Nonempty
  split : E ∪ D = (S.erase u).erase v
  disjoint : Disjoint E D
  noCross : Anticomplete J E D

namespace PairSeparation

variable {S E D : Finset V} {u v : V}

private def withPair (u v : V) (A : Finset V) : Finset V := insert u (insert v A)

private lemma mem_of_split {x : V} (h : PairSeparation J S u v E D) (hx : x ∈ E ∪ D) :
    x ∈ S ∧ x ≠ u ∧ x ≠ v := by
  rw [h.split, mem_erase, mem_erase] at hx
  tauto

private lemma symm (h : PairSeparation J S u v E D) : PairSeparation J S u v D E :=
  ⟨h.ne, h.hu, h.hv, h.right_ne, h.left_ne, by rw [union_comm, h.split], h.disjoint.symm, h.noCross.symm⟩

private lemma withPair_subset (h : PairSeparation J S u v E D) : withPair u v E ⊆ S :=
  insert_subset h.hu (insert_subset h.hv (fun _ hx => (h.mem_of_split (mem_union_left _ hx)).1))

private lemma withPair_ne (h : PairSeparation J S u v E D) : withPair u v E ≠ S := by
  obtain ⟨x, hx⟩ := h.right_ne
  have hxs := h.mem_of_split (mem_union_right _ hx)
  intro e
  have hm : x ∈ withPair u v E := e.symm ▸ hxs.1
  exact Finset.disjoint_left.mp h.disjoint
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
      exact Finset.disjoint_left.mp h.disjoint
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
        · exact Or.inr (Or.inr (mem_union.mp (h.split.symm ▸ mem_erase.mpr ⟨hv, mem_erase.mpr ⟨hu, hx⟩⟩)))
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
      · exact False.elim (h.noCross x hxe y hyd haj)
    · rcases hm y hy with hyp | hye | hyd
      · exact Or.inr ⟨hmem hxd, hp hyp D⟩
      · exact False.elim (h.noCross y hye x hxd haj.symm)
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
    exact (mem_insert.mp hu).elim h.ne
      (fun hx => (h.mem_of_split (mem_union_left _ hx)).2.1 rfl)
  obtain ⟨c, hc⟩ := hJ.vertexMinimal (insert v E) hsub (fun he => hnot (he.symm ▸ h.hu))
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
  have hh' : k = c v := by simpa [e, h.ne.symm] using hh
  exact hk (hh'.symm ▸ mem_insert_self _ _)

private lemma ne_side_degree (h : PairSeparation J S u v E D) (hJ : Critical4 J S)
    (hne : ∀ c : V → Fin 4, PC J (withPair u v D) c → c u ≠ c v) :
    4 ≤ (nb J D u).card + (nb J D v).card := by
  by_contra hn
  have hsub := (subset_insert v D).trans ((subset_insert u (insert v D)).trans h.symm.withPair_subset)
  have huD : u ∉ D := fun h' => (h.mem_of_split (mem_union_right _ h')).2.1 rfl
  have hvD : v ∉ D := fun h' => (h.mem_of_split (mem_union_right _ h')).2.2 rfl
  obtain ⟨c, hc⟩ := hJ.vertexMinimal D hsub (fun he => huD (he.symm ▸ h.hu))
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

/-- The two vertices of a separating pair have three neighbors on the equal-color
side and two on the distinct-color side. Both are high. -/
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
        rw [← mem_union, h.split]
        simp only [mem_erase]
        tauto
      exact ⟨fun ⟨ha, haj⟩ => (hp.mpr ⟨ha, fun e => hxu (e ▸ haj), fun e => hxv (e ▸ haj)⟩).elim
        (fun h => Or.inl ⟨h, haj⟩) (fun h => Or.inr ⟨h, haj⟩),
        fun ha => ha.elim (fun ⟨ha, haj⟩ => ⟨(hp.mp (Or.inl ha)).1, haj⟩)
          (fun ⟨ha, haj⟩ => ⟨(hp.mp (Or.inr ha)).1, haj⟩)⟩
    rw [he, card_union_of_disjoint (h.disjoint.mono (nb_sub _ _) (nb_sub _ _))]
  have ht : PairSeparation J S v u E D :=
    ⟨h.ne.symm, h.hv, h.hu, h.left_ne, h.right_ne, h.split.trans (by ext x; simp only [mem_erase]; tauto), h.disjoint, h.noCross⟩
  have hswap (A : Finset V) : withPair u v A = withPair v u A := insert_comm _ _ _
  have heu := h.eq_side_degree hJ heq
  have hev := ht.eq_side_degree hJ (fun c hc => (heq c ((hswap E).symm ▸ hc)).symm)
  have hd := h.ne_side_degree hJ hne
  have hu := hsplit (J.irrefl) huv
  have hv := hsplit (fun haj => huv haj.symm) (J.irrefl)
  have hdu := hdeg u h.hu
  have hdv := hdeg v h.hv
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
    refine ⟨h.left_ne, ?_⟩
    intro X hXA hX hXN hcross
    let Y := A \ X
    have hY : Y.Nonempty := by
      obtain ⟨a, ha, haX⟩ := not_subset.mp (fun hsub => hXN (Subset.antisymm hXA hsub))
      exact ⟨a, mem_sdiff.mpr ⟨ha, haX⟩⟩
    have hXY : X ∪ Y = A := union_sdiff_of_subset hXA
    have hdXY : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
    have hXB := h.disjoint.mono_left hXA
    have hYB := h.disjoint.mono_left (sdiff_subset (s := A) (t := X))
    have hsplitX : PairSeparation J S u v X (Y ∪ B) := by
      refine ⟨h.ne, h.hu, h.hv, hX, ?_, ?_, ?_, ?_⟩
      · obtain ⟨b, hb⟩ := h.right_ne
        exact ⟨b, mem_union_right _ hb⟩
      · rw [← union_assoc, hXY, h.split]
      · exact disjoint_union_right.mpr ⟨hdXY, hXB⟩
      · intro x hx y hy
        exact (mem_union.mp hy).elim (fun hy => hcross x hx y hy)
          (fun hy => h.noCross x (hXA hx) y hy)
    have hsplitY : PairSeparation J S u v Y (X ∪ B) := by
      refine ⟨h.ne, h.hu, h.hv, hY, ?_, ?_, ?_, ?_⟩
      · obtain ⟨b, hb⟩ := h.right_ne
        exact ⟨b, mem_union_right _ hb⟩
      · rw [← union_assoc, union_comm Y X, hXY, h.split]
      · exact disjoint_union_right.mpr ⟨hdXY.symm, hYB⟩
      · intro x hx y hy
        exact (mem_union.mp hy).elim (fun hy => hcross.symm x hx y hy)
          (fun hy => h.noCross x (sdiff_subset hx) y hy)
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
    have hh := (card_le_card hab).trans (hdeg u h.hu)
    rw [card_union_of_disjoint (h.disjoint.mono (nb_sub _ _) (nb_sub _ _)), ← he,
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
  refine ⟨Pack.connected h, {A}, Packing.mk ?_ ?_ ?_, hun, ?_⟩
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

/-- Nonadjacent releasable vertices with a common support create at least
three new tree components when both are deleted. -/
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

/-- A releasable member of a critical subgraph sees every releasable vertex
on its side with the same support. -/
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
          ⟨hxy, hx, hyS, hE, hD, union_sdiff_of_subset hEI,
            Finset.disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp hb).2 ha), hED⟩
        have h5 := hp.high_of_cut hJ hJ5
        have he := (critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 h5
        have hc := hp.l310_components hJ hJ5
        have hcover : nb G X x ⊆ E ∪ D := by
          rw [hp.split]
          exact hN.trans (he.2 ▸ hJA)
        exact bound_tree_parts_by_two hP hPnon hcover
          (tree_parts_connected_bucket hJG hP hc.1 (hEI.trans Csubset))
          (tree_parts_connected_bucket hJG hP hc.2 (sdiff_subset.trans Csubset))
    · have he : (S.erase x).erase y = S.erase x := erase_eq_of_notMem
        (fun h => hyS (mem_of_mem_erase h))
      exact apply_connected (he.symm ▸ hJ.connected_erase hx) Csubset hJA
  omega

/-- Lemma 3.11. Sharers of the support of a releasable critical vertex
form a clique, with the stated bound on sharers outside the critical subgraph. -/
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

/- From B12.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

private lemma pack_extend {Q : Finset V} {v : V} (hQ : Pack G Q) (hv : v ∉ Q)
    (ha : ∀ a ∈ Q, G.Adj v a) : Five G (insert v Q) :=
  ⟨hQ.1.insert (fun x hx _ => ha x hx), by rw [card_insert_of_notMem hv, hQ.2]⟩

private lemma five_erase {F : Finset V} {v : V} (hF : Five G F) (hv : v ∈ F) :
    Pack G (F.erase v) :=
  ⟨hF.1.sub (erase_subset _ _), by rw [card_erase_of_mem hv, hF.2]⟩

private lemma five_class_of_pack {F K R : Finset V} (hF : Five G F) (hK : Five G K)
    (hR : Pack G R) (hRF : R ⊆ F) (hRK : R ⊆ K) : fiveClass G F = fiveClass G K :=
  FiveReach.class_eq (.single ⟨hF, hK, hR.2 ▸ card_le_card
    (show R ⊆ F ∩ K from fun _ h => mem_inter.mpr ⟨hRF h, hRK h⟩)⟩)

private lemma five_contains_vacancy {s : State G} {v : V} {F : Finset V}
    (hF : Five G F) (hFD : F ⊆ insert v s.left) : v ∈ F := by
  by_contra h
  exact s.freeLeft F (fun a ha => (mem_insert.mp (hFD ha)).resolve_left (fun e => h (e ▸ ha))) hF

/-- Each occupant of a present label belongs to a pack witnessing that label. -/
lemma present_occupant_pack {s : State G} (hG : Host G) {C : Finset V} {a : V}
    (hC : Present (G := G) s.left C) (ha : a ∈ s.left ∩ C) :
    ∃ R, LabelledPack (G := G) s.left R C ∧ a ∈ R := by
  obtain ⟨R, hRX, hR, F, hF, hRF, rfl⟩ := hC
  obtain ⟨haX, haC⟩ := mem_inter.mp ha
  by_cases haR : a ∈ R
  · exact ⟨R, ⟨hRX, hR, F, hF, hRF, rfl⟩, haR⟩
  have hn : ∃ b ∈ R, ¬ G.Adj a b := by
    by_contra hn
    push Not at hn
    exact s.freeLeft _ (insert_subset haX hRX) (pack_extend hR haR hn)
  obtain ⟨b, hbR, hab⟩ := hn
  have hRC : R ⊆ fiveClass G F := hRF.trans (FiveReach.subset_class .refl hF)
  rcases (hG.l29 hF).1 with ⟨hC, _, _⟩ | ⟨U, T, hUT, hcore, _⟩
  · exact False.elim (hab (hC a haC b (hRC hbR) (fun h => haR (h ▸ hbR))))
  · rw [hUT] at haC hRC
    have haT : a ∈ T := (mem_union.mp haC).resolve_left
      (fun h => hab (hcore.u a h b (hRC hbR) (fun e => haR (e.symm ▸ hbR))))
    have hbT : b ∈ T := (mem_union.mp (hRC hbR)).resolve_left
      (fun h => hab (hcore.hCT b h a haT).symm)
    have hRU : R.erase b ⊆ U := by
      intro z hz
      exact (mem_union.mp (hRC (mem_of_mem_erase hz))).resolve_right (fun h =>
        hcore.hT z h b hbT (hR.1 z (mem_of_mem_erase hz) b hbR (mem_erase.mp hz).1))
    let P := insert a (R.erase b)
    have hP : Pack G P :=
      ⟨(hR.1.sub (erase_subset _ _)).insert (fun z hz _ => (hcore.hCT z (hRU hz) a haT).symm),
        by rw [card_insert_of_notMem (fun h => haR (mem_of_mem_erase h)), card_erase_of_mem hbR, hR.2]⟩
    have hPX : P ⊆ s.left := insert_subset haX ((erase_subset _ _).trans hRX)
    have hPcl : P ⊆ U ∪ T := insert_subset (mem_union_right _ haT) (hRU.trans subset_union_left)
    obtain ⟨z, hzU, hzR⟩ : ∃ z ∈ U, z ∉ R.erase b := by
      have hne : ¬ U ⊆ R.erase b := fun h => by
        have hc := card_le_card h
        rw [card_erase_of_mem hbR, hR.2] at hc
        have := hcore.c4
        omega
      exact not_subset.mp hne
    have hza : z ≠ a := fun h => Finset.disjoint_left.mp hcore.disj hzU (h.symm ▸ haT)
    have hzP : z ∉ P := fun h => (mem_insert.mp h).elim hza hzR
    have hL := pack_extend hP hzP (fun p hp => hcore.u z hzU p (hPcl hp) (fun e => hzP (e ▸ hp)))
    have hsub : insert z P ⊆ fiveClass G F := hUT.symm ▸ insert_subset (mem_union_left _ hzU) hPcl
    exact ⟨P, ⟨hPX, hP, insert z P, hL, subset_insert _ _,
      (hG.reach_of_class_subset hF hL hsub).class_eq.symm⟩, mem_insert_self _ _⟩

/-- At a four-contact incidence, the witnessing pack exhausts its occupants
and misses the occupants of every other present label on that side. -/
lemma l44_at_four {s : State G} (hG : Host G) (hs : s.Primary) {v : V} {C : Finset V}
    (hv : v ∈ s.vacancies) (hI : Incidence (G := G) s.left v C) (h4 : (nb G s.left v).card = 4) :
    s.left ∩ C = nb G s.left v ∧ Pack G (s.left ∩ C) ∧
      ∀ D, D ≠ C → Present (G := G) s.left D → Disjoint (s.left ∩ C) (s.left ∩ D) := by
  obtain ⟨F, hFD, hF, hFC⟩ := hI
  have hvF := five_contains_vacancy hF hFD
  have hFv : F.erase v ⊆ nb G s.left v := by
    intro a ha
    obtain ⟨hne, haF⟩ := mem_erase.mp ha
    exact mem_nb.mpr ⟨(mem_insert.mp (hFD haF)).resolve_left hne, hF.1 v hvF a haF hne.symm⟩
  have he := eq_of_subset_of_card_le hFv (by rw [card_erase_of_mem hvF, hF.2, h4])
  have hpack := he ▸ five_erase hF hvF
  have hRed := (l34_four hG hs hv hF hFD h4).2.1
  have hPresent : Present (G := G) s.left C :=
    ((incidence_iff_present hG hs hv).mp ⟨F, hFD, hF, hFC⟩).1
  have hsub : nb G s.left v ⊆ s.left ∩ C := fun a ha => mem_inter.mpr
    ⟨nb_sub _ _ ha, hFC ▸ FiveReach.subset_class .refl hF (mem_of_mem_erase (he.symm ▸ ha))⟩
  have hboundary : s.left ∩ C = nb G s.left v := by
    apply Subset.antisymm _ hsub
    intro a ha
    obtain ⟨R, hR, haR⟩ := present_occupant_pack hG hPresent ha
    have haN : v ∈ C := hFC ▸ FiveReach.subset_class .refl hF hvF
    exact mem_nb.mpr ⟨(mem_inter.mp ha).1, (l35 hG hs hv hR haN).1 a haR⟩
  refine ⟨hboundary, hboundary.symm ▸ hpack, ?_⟩
  intro D hne hD
  apply Finset.disjoint_left.mpr
  intro a ha haD
  obtain ⟨R', hp', haR'⟩ := present_occupant_pack hG hD haD
  have hf : R' = F.erase v := by
    by_contra hn
    exact Finset.disjoint_left.mp (red_isolated hRed hp'.2.1 hp'.1 hn)
      (he.symm ▸ hboundary ▸ ha) haR'
  obtain ⟨K', hK', hRK', hKD'⟩ := hp'.2.2
  exact hne (hKD'.symm.trans ((five_class_of_pack hK' hF hp'.2.1 hRK'
    (hf.symm ▸ erase_subset _ _)).trans hFC))

end State

end

end BK

/- From B15b.lean. -/
namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ExposureShape

variable {T I P R : Finset V} {x y z : V}

end ExposureShape

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace DeletionPair

variable {Z C C' : Finset V} {x y : V}

end DeletionPair

end BK

namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


lemma support_five (hG : Host G) {s : State G} (hs : s.Primary) {x : V}
    (hx : x ∈ s.left) (hr : s.ReleasableLeft x) :
    Five G (insert x (nb G s.right x)) := by
  have hQ := (releasable_support hG hs hx hr).2.2.2.1
  exact ⟨hQ.1.insert (fun _ hv _ => (mem_nb.mp hv).2),
    by rw [card_insert_of_notMem (fun hv => (mem_nb.mp hv).2.ne rfl),hQ.2]⟩

end BK

namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace O5Copy

end O5Copy

namespace O5Dynamics


end O5Dynamics

end BK

namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

/- From B17.lean. -/
namespace BK
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]


@[simp] lemma mem_releasables_bk {s : State G} {v : V} :
    v ∈ s.releasables ↔ v ∈ s.left ∧ s.ReleasableLeft v := by
  classical
  exact mem_filter


@[simp] lemma mem_group_bk {s : State G} {Q : Finset V} {v : V} :
    v ∈ s.group Q ↔ v ∈ s.releasables ∧ nb G s.right v = Q := by
  classical
  exact mem_filter

lemma group_support_on_right (hG : Host G) {s : State G} (hs : s.Primary)
    {x : V} (hx : x ∈ s.releasables) :
    s.right ∩ s.supportClass x = nb G s.right x := by
  obtain ⟨hxL,hxR⟩ := mem_releasables_bk.mp hx
  let p := (s.vacateLeft hxL).swap
  have hp : p.Primary := primary_swap (primary_vacate hs hxL hxR)
  have hpv : x ∈ p.vacancies := mem_insert_self _ _
  have hPack := (releasable_support hG hs hxL hxR).2.2.2.1
  have hi : Incidence (G := G) p.left x (s.supportClass x) :=
    ⟨insert x (nb G s.right x),insert_subset_insert _ (nb_sub _ _),
      support_five hG hs hxL hxR,rfl⟩
  exact (l44_at_four hG hp hpv hi hPack.2).1

lemma l75_geometry (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hP : 2 ≤ (s.group (nb G s.right x)).card) :
    let Q := nb G s.right x
    let P := s.group Q
    let D := s.supportClass x
    Clq G P ∧ P ⊆ S ∧ s.right ∩ D = Q ∧ P.card + 4 ≤ D.card ∧
      D.card ≤ 8 ∧ ∃ A ⊆ D, Clq G A ∧ A.card = 6 := by
  classical
  let Q := nb G s.right x
  let P := s.group Q
  let D := s.supportClass x
  have hxR := ((s.critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 hx5).1
  change 2 ≤ P.card at hP
  have hxP : x ∈ P := mem_group_bk.mpr ⟨mem_releasables_bk.mpr ⟨hS hx,hxR⟩,rfl⟩
  have hDef : P = s.left.filter (fun v => s.ReleasableLeft v ∧ nb G s.right v = Q) := by
    ext v
    simp only [P,mem_group_bk,mem_releasables_bk,mem_filter,and_assoc]
  have hp := l311 hG hs hJ hJG hS hx hxR
  change Clq G (s.left.filter _) ∧ _ ∧ _ at hp
  rw [← hDef] at hp
  have hPJ := hp.2.2 ⟨x,mem_inter.mpr ⟨hxP,hx⟩,hx5⟩
  have hQ := (releasable_support hG hs (hS hx) hxR).2.2.2.1
  have hClique : Clq G (P ∪ Q) := by
    intro a ha b hb hne
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hp.1 a ha b hb hne
    · exact (mem_nb.mp ((mem_group_bk.mp ha).2.symm ▸ hb)).2
    · exact (mem_nb.mp ((mem_group_bk.mp hb).2.symm ▸ ha)).2.symm
    · exact hQ.1 a ha b hb hne
  have hF := support_five hG hs (hS hx) hxR
  have hSub : insert x Q ⊆ P ∪ Q := insert_subset (mem_union_left _ hxP) subset_union_right
  have hU := FiveReach.clique_subset_class hF hClique hSub
  change P ∪ Q ⊆ D at hU
  have hSize : (P ∪ Q).card = P.card + 4 := by
    rw [card_union_of_disjoint (s.sepSides.mono (hPJ.trans hS) (nb_sub _ _)),hQ.2]
  obtain ⟨A,hA,hA6⟩ := exists_subset_card_eq (show 6 ≤ (P ∪ Q).card by omega)
  exact ⟨hp.1,hPJ,group_support_on_right hG hs (mem_releasables_bk.mpr ⟨hS hx,hxR⟩),
    hSize ▸ card_le_card hU,hG.class_card hF,A,hA.trans hU,hClique.sub hA,hA6⟩

section MoveReach

variable {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root base : State G)

end MoveReach

end BK

/- From B19.lean. -/
namespace BK
open Finset State
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma l82_group_contacts (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5) :
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card := by
  classical
  let P := s.group (nb G s.right x)
  obtain ⟨_,hPS,_,hSize,hMax,_⟩ := l75_geometry hG hs hJ hJG hS hx hx5 hGroup
  refine ⟨hGroup,by omega,by omega,?_⟩
  have hOut (v : V) (hv : v ∈ P) : (nb G (s.left \ S) v).card ≤ if v ∈ A then 0 else 1 := by
    have hRel := mem_releasables_bk.mp (mem_group_bk.mp hv).1
    have hSide := (releasable_support hG hs hRel.1 hRel.2).2.2.1
    have hSub : nb J S v ⊆ nb G S v := fun w hw =>
      mem_nb.mpr ⟨(mem_nb.mp hw).1,hJG (mem_nb.mp hw).2⟩
    have hMin := (hJ.min_degree (hPS hv)).trans (card_le_card hSub)
    have he : nb G (s.left \ S) v = nb G s.left v \ nb G S v := by
      ext w
      simp only [mem_nb,mem_sdiff]
      tauto
    rw [he,card_sdiff_of_subset (nb_mono hS v),hSide]
    split_ifs with h
    · have hh := card_le_card hSub
      rw [h5 v h] at hh
      omega
    · omega
  calc
    contacts G P (s.left \ S) ≤ ∑ v ∈ P, if v ∈ A then 0 else 1 := sum_le_sum hOut
    _ = P.card - A.card := by
      have hEq : P.filter (fun v => v ∉ A) = P \ A := by ext v; simp
      rw [show (∑ v ∈ P, if v ∈ A then 0 else (1 : ℕ)) =
        ∑ v ∈ P, if v ∉ A then 1 else 0 by apply sum_congr rfl; intro v _; split_ifs <;> simp_all]
      rw [← sum_filter,hEq,sum_const,nsmul_eq_mul,Nat.mul_one,card_sdiff_of_subset hA]
      rfl

end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ hG J _ s hs S hJ hJG hS x hx hx5 hGroup A hA h5
  exact BK.l82_group_contacts hG hs hJ hJG hS hx hx5 hGroup hA h5
