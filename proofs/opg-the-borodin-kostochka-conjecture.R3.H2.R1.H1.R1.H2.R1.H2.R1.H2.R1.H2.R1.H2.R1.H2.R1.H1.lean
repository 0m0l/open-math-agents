import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- From B0.lean. -/
namespace BK

open Finset

section defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `v` inside `S`. -/
def nb (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

/-- `S` is a clique. -/
def Clq (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b

/-- `c` is a proper colouring on `S`. -/
def PC {k : ℕ} (S : Finset V) (c : V → Fin k) : Prop := ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- A minimum counterexample. -/
structure Host : Prop where
  deg : ∀ v, (nb G univ v).card ≤ 9
  clq : ∀ S, Clq G S → S.card ≤ 8
  nc : ∀ c : V → Fin 8, ¬ PC G univ c
  min : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    Fintype.card W < Fintype.card V → (∀ v, (nb K univ v).card ≤ 9) →
    (∀ S, Clq K S → S.card ≤ 8) → ∃ c : W → Fin 8, PC K univ c

end defs

section basic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp] lemma mem_nb {S : Finset V} {v u : V} : u ∈ nb G S v ↔ u ∈ S ∧ G.Adj v u := by simp [nb]

lemma nb_sub (S : Finset V) (v : V) : nb G S v ⊆ S := filter_subset _ _

lemma nb_mono {S T : Finset V} (h : S ⊆ T) (v : V) : nb G S v ⊆ nb G T v := filter_subset_filter _ h

lemma Clq.sub {S T : Finset V} (h : Clq G T) (hs : S ⊆ T) : Clq G S :=
  fun a ha b hb => h a (hs ha) b (hs hb)

end basic

end BK

/- From B8.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex set that induces a five-clique. -/
def Five (G : SimpleGraph V) (K : Finset V) : Prop := Clq G K ∧ K.card = 5

namespace FiveReach

end FiveReach

namespace Core

end Core

namespace SpecialPair

end SpecialPair

end BK

/- From B9.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges of the induced graph on (Y), as unordered pairs of vertices. -/
def inducedEdges (Y : Finset V) : Finset (Sym2 V) := G.edgeFinset ∩ Y.sym2

def edgeCount (Y : Finset V) : ℕ := (inducedEdges G Y).card

def Pack (Q : Finset V) : Prop := Clq G Q ∧ Q.card = 4

def covered (P : Finset (Finset V)) : Finset V := P.biUnion id

def unpacked (Y : Finset V) (P : Finset (Finset V)) : Finset V := Y \ covered P

structure Packing (Y : Finset V) (P : Finset (Finset V)) : Prop where
  blocks : ∀ Q ∈ P, Pack G Q
  inside : ∀ Q ∈ P, Q ⊆ Y
  disjoint : ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint Q R

def packValue (Y : Finset V) (P : Finset (Finset V)) : ℕ :=
  edgeCount G (unpacked Y P) + 7 * P.card

def packings (Y : Finset V) : Finset (Finset (Finset V)) :=
  univ.filter (Packing G Y)

def alpha (Y : Finset V) : ℕ :=
  (packings G Y).sup (packValue G Y)

def marginal (Y : Finset V) (x : V) : ℤ :=
  (alpha G Y : ℤ) - alpha G (Y.erase x)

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

lemma Packing.sub {Y : Finset V} {P Q : Finset (Finset V)} (h : Packing G Y P)
    (hQP : Q ⊆ P) : Packing G Y Q :=
  ⟨fun B hB => h.blocks B (hQP hB), fun B hB => h.inside B (hQP hB),
    fun B hB C hC => h.disjoint B (hQP hB) C (hQP hC)⟩

@[simp] lemma mem_packings {Y : Finset V} {P : Finset (Finset V)} :
    P ∈ packings G Y ↔ Packing G Y P := by simp [packings]

lemma packValue_le_alpha {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G Y P) : packValue G Y P ≤ alpha G Y :=
  le_sup (f := packValue G Y) (mem_packings.mpr hP)

lemma exists_maximizingPacking (Y : Finset V) :
    ∃ P, Packing G Y P ∧ packValue G Y P = alpha G Y := by
  have he : Packing G Y ∅ := ⟨by simp, by simp, by simp⟩
  obtain ⟨P, hP, hmax⟩ := exists_max_image (packings G Y) (packValue G Y)
    ⟨∅, mem_packings.mpr he⟩
  exact ⟨P, mem_packings.mp hP, le_antisymm (le_sup hP) (Finset.sup_le hmax)⟩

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
      ⟨(hP.sub (erase_subset _ _)).blocks, fun B hB v hv =>
        mem_erase.mpr ⟨fun e => hdx B hB (e ▸ hv), hP.inside B (mem_of_mem_erase hB) hv⟩,
        (hP.sub (erase_subset _ _)).disjoint⟩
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
      ⟨hP.blocks, fun Q hQ v hv => mem_erase.mpr
        ⟨fun e => hn (mem_covered.mpr ⟨Q, hQ, e ▸ hv⟩), hP.inside Q hQ hv⟩, hP.disjoint⟩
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

def FiveFree (G : SimpleGraph V) (Y : Finset V) : Prop :=
  ∀ K ⊆ Y, ¬ Five G K

structure State (G : SimpleGraph V) where
  left : Finset V
  right : Finset V
  vacancies : Finset V
  sepSides : Disjoint left right
  sepLeft : Disjoint left vacancies
  sepRight : Disjoint right vacancies
  cover : left ∪ right ∪ vacancies = univ
  freeLeft : FiveFree G left
  freeRight : FiveFree G right

namespace State

def value (s : State G) : ℕ := alpha G s.left + alpha G s.right + 5 * s.vacancies.card

def Primary (s : State G) : Prop := ∀ t : State G, s.value ≤ t.value

def swap (s : State G) : State G :=
  ⟨s.right, s.left, s.vacancies, s.sepSides.symm, s.sepRight, s.sepLeft,
    by rw [union_comm s.right, s.cover], s.freeRight, s.freeLeft⟩

lemma primary_swap {s : State G} (h : s.Primary) : s.swap.Primary := by
  intro t
  simpa only [value, swap, add_comm (alpha G s.right) (alpha G s.left)] using h t

def OpenLeft (s : State G) (v : V) := FiveFree G (insert v s.left)

def fillLeft (s : State G) {v : V} (hv : v ∈ s.vacancies) (ho : s.OpenLeft v) : State G where
  left := insert v s.left
  right := s.right
  vacancies := s.vacancies.erase v
  sepSides := Finset.disjoint_left.mpr (by
    intro x hx hy
    rcases mem_insert.mp hx with rfl | hx
    · exact Finset.disjoint_left.mp s.sepRight hy hv
    · exact Finset.disjoint_left.mp s.sepSides hx hy)
  sepLeft := Finset.disjoint_left.mpr (by
    intro x hx hy
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_erase.mp hy).1 rfl
    · exact Finset.disjoint_left.mp s.sepLeft hx (mem_of_mem_erase hy))
  sepRight := s.sepRight.mono_right (erase_subset _ _)
  cover := by
    ext x
    have hh : x ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ _
    rw [mem_union, mem_union] at hh
    simp only [mem_union, mem_insert, mem_erase, mem_univ, iff_true]
    by_cases hx : x = v <;> tauto
  freeLeft := ho
  freeRight := s.freeRight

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

end State

namespace Critical4

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

end Critical4

end

end BK

/- From Pilot.lean. -/
namespace BK

open Finset State
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma clq_bound_of_cliqueFree {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (h : G.CliqueFree 9) (T : Finset W) (hT : Clq G T) : T.card ≤ 8 := by
  by_contra hn
  obtain ⟨S,hST,h9⟩ := exists_subset_card_eq (show 9 ≤ T.card by omega)
  exact h S ⟨fun _ hv _ hw e => hT _ (hST hv) _ (hST hw) e,h9⟩

private lemma cliqueFree_of_clq_bound {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (h : ∀ T : Finset W, Clq G T → T.card ≤ 8) : G.CliqueFree 9 := by
  intro T hT
  have hb := h T (fun _ hv _ hw e => hT.1 hv hw e)
  rw [hT.2] at hb
  omega

private lemma degree_count {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) :
    (G.neighborSet v).ncard = (nb G univ v).card := by
  rw [Set.ncard_eq_toFinset_card',show (G.neighborSet v).toFinset = nb G univ v by ext w; simp]

private lemma host_of_minimal {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hDeg : ∀ v, (G.neighborSet v).ncard ≤ 9) (hCl : G.CliqueFree 9)
    (hNo : ¬ G.Colorable 8)
    (hMin : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), Fintype.card U < Fintype.card W →
      (∀ v, (K.neighborSet v).ncard ≤ 9) → K.CliqueFree 9 → K.Colorable 8) : Host G := by
  refine ⟨fun v => degree_count G v ▸ hDeg v, clq_bound_of_cliqueFree hCl,?_,?_⟩
  · intro c hc
    exact hNo ⟨SimpleGraph.Coloring.mk c fun {u v} he => hc u (mem_univ _) v (mem_univ _) he⟩
  · intro U _ _ K _ hCard hD hC
    obtain ⟨d⟩ := hMin U K hCard (fun v => (degree_count K v).symm ▸ hD v) (cliqueFree_of_clq_bound hC)
    exact ⟨d,fun u _ v _ h => d.valid h⟩

end BK

open Finset BK BK.State
open scoped Classical

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro V _ _ G _ bounded uncolorable minimal paths initial extra
  let hG : Host G := BK.host_of_minimal G bounded.2 bounded.1 uncolorable
    (fun W _ J smaller degree clique => minimal W J smaller ⟨clique, degree⟩)
  let F:=Finset V
  let T:=F×F×F
  let k (Q:F):=G.IsClique (Q:Set V)
  let f (X:F):=∀ Q⊆X,k Q→Q.card≠5
  let a (X:F):=Finset.sup (Finset.univ.filter (fun B:Finset F=>
    (∀ Q∈B,k Q∧Q.card=4)∧(∀ Q∈B,Q⊆X)∧(B:Set F).PairwiseDisjoint id))
    (fun B=>(G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
  let ok (s:T):=Disjoint s.1 s.2.1∧Disjoint s.1 s.2.2∧Disjoint s.2.1 s.2.2∧
    s.1∪s.2.1∪s.2.2=Finset.univ∧f s.1∧f s.2.1
  let p (s:T):=a s.1+a s.2.1+5*s.2.2.card
  let m (s:T):=∀ t,ok t→p s≤p t
  let r (s t:T):=ok t∧∃ v∈s.2.2, ∃ w, let X:=s.1; let Y:=s.2.1
    (w∈X∧¬f (insert v X)∧t=((insert v X).erase w,Y,insert w (s.2.2.erase v))∧a t.1≤a X)∨
    (w∈Y∧¬f (insert v Y)∧t=(X,(insert v Y).erase w,insert w (s.2.2.erase v))∧a t.2.1≤a Y)
  let rev (s:T):=(s.2.1,s.1,s.2.2)
  let del (s:T) x:=(s.1.erase x,s.2.1,insert x s.2.2)
  let put (s:T) x:=(insert x s.1,s.2.1,s.2.2.erase x)
  let L (s t:T):=(∃ v∈s.2.2,∃ w∈s.1,¬f (insert v s.1)∧t=del (put s v) w)∨(∃ v∈s.2.2,t=put s v)
  let coords (s : State G) : T := (s.left, s.right, s.vacancies)
  have freeIff (X : F) : f X ↔ FiveFree G X :=
    ⟨fun h Q hQ h5 => h Q hQ h5.1 h5.2,
      fun h Q hQ hc he => h Q hQ ⟨hc, he⟩⟩
  let make (s : T) (hs : ok s) : State G :=
    ⟨s.1, s.2.1, s.2.2, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
      (freeIff _).mp hs.2.2.2.2.1, (freeIff _).mp hs.2.2.2.2.2⟩
  have made (s : T) (hs : ok s) : coords (make s hs) = s :=
    Prod.ext rfl (Prod.ext rfl rfl)
  have valid (s : State G) : ok (coords s) :=
    ⟨s.sepSides, s.sepLeft, s.sepRight, s.cover, (freeIff _).mpr s.freeLeft,
      (freeIff _).mpr s.freeRight⟩
  have packing (X : F) : a X = BK.alpha G X := by
    have same : Finset.univ.filter (fun B : Finset F =>
        (∀ Q ∈ B, k Q ∧ Q.card = 4) ∧ (∀ Q ∈ B, Q ⊆ X) ∧
          (B : Set F).PairwiseDisjoint id) = BK.packings G X := by
      ext B
      simp only [BK.packings, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.blocks, h.inside, h.disjoint⟩⟩
    exact congrArg (fun B => B.sup (BK.packValue G X)) same
  have score (s : State G) : p (coords s) = s.value := by
    simp only [p, coords, packing, State.value]
  have primary (s : State G) : m (coords s) ↔ s.Primary := by
    constructor
    · intro h t
      simpa only [score] using h (coords t) (valid t)
    · intro h t ht
      change p (coords s) ≤ p t
      rw [← made t ht, score, score]
      exact h (make t ht)
  let good (s : T) := ok s ∧ m s ∧ s.2.2.card ≤ 1
  let R (s t : T) := ok t ∧ m t ∧ t.2.2.card ≤ 1 ∧ (extra s t ∨ L s t ∨ L (rev s) (rev t))
  let reach := Relation.ReflTransGen R
  have move (s t : T) (hs : good s) (h : r s t) : R s t := by
    obtain ⟨validT, v, hv, w, left | right⟩ := h
    · obtain ⟨hw, blocked, he, hle⟩ := left
      have hwN : w ∉ s.2.2 := fun hwV => disjoint_left.mp hs.1.2.1 hw hwV
      have hc : t.2.2.card = s.2.2.card := by
        rw [he, card_insert_of_notMem (fun h => hwN (mem_of_mem_erase h)),
          card_erase_of_mem hv, Nat.sub_add_cancel (card_pos.mpr ⟨v, hv⟩)]
      have hm : m t := by
        intro q hq
        apply Nat.le_trans ?_ (hs.2.1 q hq)
        change a t.1 + a t.2.1 + 5 * t.2.2.card ≤ a s.1 + a s.2.1 + 5 * s.2.2.card
        rw [hc, congrArg (fun x : T => x.2.1) he]
        exact Nat.add_le_add_right (Nat.add_le_add_right hle _) _
      exact ⟨validT, hm, hc.symm ▸ hs.2.2,
        Or.inr (Or.inl (Or.inl ⟨v, hv, w, hw, blocked, he⟩))⟩
    · obtain ⟨hw, blocked, he, hle⟩ := right
      have hwN : w ∉ s.2.2 := fun hwV => disjoint_left.mp hs.1.2.2.1 hw hwV
      have hc : t.2.2.card = s.2.2.card := by
        rw [he, card_insert_of_notMem (fun h => hwN (mem_of_mem_erase h)),
          card_erase_of_mem hv, Nat.sub_add_cancel (card_pos.mpr ⟨v, hv⟩)]
      have hm : m t := by
        intro q hq
        apply Nat.le_trans ?_ (hs.2.1 q hq)
        change a t.1 + a t.2.1 + 5 * t.2.2.card ≤ a s.1 + a s.2.1 + 5 * s.2.2.card
        rw [hc, congrArg Prod.fst he]
        exact Nat.add_le_add_right (Nat.add_le_add_left hle _) _
      refine ⟨validT, hm, hc.symm ▸ hs.2.2,
        Or.inr (Or.inr (Or.inl ⟨v, hv, w, hw, blocked, ?_⟩))⟩
      rw [he]
  have good_path {s t} (path : reach s t) (hs : good s) : good t := by
    cases path with
    | refl => exact hs
    | tail _ e => exact ⟨e.1, e.2.1, e.2.2.1⟩
  have convert {s t} (path : Relation.ReflTransGen r s t) (hs : good s) : reach s t := by
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (move _ _ (good_path ih hs) e)
  have full_reachable (s : T) (hs : good s) : ∃ t, reach s t ∧ t.2.2 = ∅ := by
    obtain ⟨t, ht, openSide⟩ := paths s hs.1 hs.2.1 hs.2.2
    have path := convert ht hs
    have htGood := good_path path hs
    by_cases empty : t.2.2 = ∅
    · exact ⟨t, path, empty⟩
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr empty
    have erased : t.2.2.erase v = ∅ := by
      apply card_eq_zero.mp
      rw [card_erase_of_mem hv]
      have := htGood.2.2
      omega
    let u := make t htGood.1
    have hu : u.Primary := (primary u).mp ((made t htGood.1).symm ▸ htGood.2.1)
    rcases openSide v hv with left | right
    · have ho := (freeIff _).mp left
      let b := u.fillLeft hv ho
      have pb := (open_fill hG hu hv ho).2.2
      have edge : R t (coords b) :=
        ⟨valid b, (primary b).mpr pb, by change (t.2.2.erase v).card ≤ 1; simp [erased],
          Or.inr (Or.inl (Or.inr ⟨v, hv, rfl⟩))⟩
      exact ⟨coords b, path.tail edge, erased⟩
    · have ho := (freeIff _).mp right
      let b := (u.swap.fillLeft hv ho).swap
      have pb := primary_swap (open_fill hG (primary_swap hu) hv ho).2.2
      have edge : R t (coords b) :=
        ⟨valid b, (primary b).mpr pb, by change (t.2.2.erase v).card ≤ 1; simp [erased],
          Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩))⟩
      exact ⟨coords b, path.tail edge, erased⟩
  let seen (s : T) := univ.filter (reach s)
  obtain ⟨start, hvalid, hfull, hmin⟩ := initial
  have existsCard : ∃ n, ∃ s, good s ∧ (seen s).card = n :=
    ⟨_, start, ⟨hvalid, hmin, by simp [hfull]⟩, rfl⟩
  obtain ⟨root, hroot, hsize⟩ := Nat.find_spec existsCard
  have back (t : T) (ht : reach root t) : reach t root := by
    have subset : seen t ⊆ seen root := fun u hu =>
      mem_filter.mpr ⟨mem_univ _, ht.trans (mem_filter.mp hu).2⟩
    have bound := Nat.find_min' existsCard ⟨t, good_path ht hroot, rfl⟩
    have eq := eq_of_subset_of_card_le subset (hsize ▸ bound)
    exact (mem_filter.mp (eq.symm ▸ (show root ∈ seen root from
      mem_filter.mpr ⟨mem_univ _, .refl⟩))).2
  obtain ⟨s, path, full⟩ := full_reachable root hroot
  have goodS := good_path path hroot
  exact ⟨s, goodS.1, goodS.2.1, full, fun t st => (back t (path.trans st)).trans path⟩
