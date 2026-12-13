import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace FranklCompression
open Finset
variable {α : Type*} [DecidableEq α]

/-- A union-closed family containing {i,j} has an abundant coordinate, also when i=j. -/
theorem pair_abundance (F : Finset (Finset α)) (i j : α)
    (union_mem : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (pair_mem : {i,j} ∈ F) :
    F.card ≤ 2 * (F.filter (i ∈ ·)).card ∨ F.card ≤ 2 * (F.filter (j ∈ ·)).card := by
  classical
  let I := F.filter (i ∈ ·)
  let J := F.filter (j ∈ ·)
  let D := F \ (I ∪ J)
  have miss {A : Finset α} (ha : A ∈ D) : A ∈ F ∧ i ∉ A ∧ j ∉ A := by
    simp [D, I, J, not_or, not_and] at ha
    exact ⟨ha.1, ha.2.1 ha.1, ha.2.2 ha.1⟩
  have inject_bound : D.card ≤ (I ∩ J).card := by
    apply card_le_card_of_injOn (fun A => A ∪ {i,j})
    · intro A ha
      have hm := union_mem A (miss ha).1 _ pair_mem
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm, by simp⟩, mem_filter.mpr ⟨hm, by simp⟩⟩
    · intro A ha B hb he
      have back {T : Finset α} (h : T ∈ D) : (T ∪ {i,j}) \ {i,j} = T := by
        have ht := miss h
        ext t
        by_cases hi : t = i <;> by_cases hj : t = j <;> simp_all
      exact (back ha).symm.trans ((congrArg (fun T : Finset α => T \ {i,j}) he).trans (back hb))
  have sub : I ∪ J ⊆ F := union_subset (filter_subset ..) (filter_subset ..)
  have hd : D.card = F.card - (I ∪ J).card := card_sdiff_of_subset sub
  have hi := card_union_add_card_inter I J
  change F.card ≤ 2 * I.card ∨ F.card ≤ 2 * J.card
  omega
end FranklCompression

namespace FranklReduction
open Finset
abbrev Rule := ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
    (∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card

theorem finite_case (R : Rule) {n} (F : Finset (Finset (Fin n)))
    (he : ∅ ∈ F) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hn : ∃ A ∈ F, A.Nonempty) (hc : ∀ i, ∃ A ∈ F, i ∈ A)
    (hs : ∀ i j, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) :
    ∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card := by
  classical
  by_cases h : ∃ i j : Fin n, ({i,j} : Finset _) ∈ F
  · obtain ⟨i,j,h⟩ := h
    rcases FranklCompression.pair_abundance F i j hu h with h|h
    · exact ⟨i,h⟩
    · exact ⟨j,h⟩
  have hsize : ∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card := by
    intro A ha
    by_contra! hA
    have hpos := card_pos.mpr hA.1
    rcases (show A.card = 1 ∨ A.card = 2 by omega) with h'|h'
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h'
      exact h ⟨i,i,by simpa using ha⟩
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h'
      exact h ⟨i,j,ha⟩
  apply R n F he hu hn hc hs hsize
  by_contra! hi
  obtain ⟨T,hT,hmin⟩ := (F.filter Finset.Nonempty).exists_min_image Finset.card
    (by obtain ⟨A,ha,hne⟩ := hn; exact ⟨A,mem_filter.mpr ⟨ha,hne⟩⟩)
  obtain ⟨hTF,hTn⟩ := mem_filter.mp hT
  have h3 := (hsize T hTF).resolve_left hTn.ne_empty
  obtain ⟨i,hiT,j,hjT,hij⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨B,hB,hsplit⟩ := hs i j hij
  have smaller (u v : Fin n) (huT : u ∈ T) (hvT : v ∈ T) (huB : u ∈ B) (hvB : v ∉ B) : False := by
    have hne : (T ∩ B).Nonempty := ⟨u,mem_inter.mpr ⟨huT,huB⟩⟩
    have lo := hmin (T ∩ B) (mem_filter.mpr ⟨hi T hTF B hB,hne⟩)
    have lt := card_lt_card (show T ∩ B ⊂ T from
      Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun eq => hvB (mem_inter.mp (eq ▸ hvT)).2⟩)
    omega
  rcases hsplit with h' | h'
  · exact smaller i j hiT hjT h'.1 h'.2
  · exact smaller j i hjT hiT h'.1 h'.2

end FranklReduction

namespace FranklReduction
open Finset

set_option maxHeartbeats 2400000 in
open Classical in
theorem transfer (R : Rule) (α : Type) (G : Finset (Set α))
    (gu : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) (gn : ∃ A ∈ G, A.Nonempty) :
    ∃ a : α, G.card ≤ 2 * (G.filter (fun A => a ∈ A)).card := by
  classical
  let F := insert (∅ : Set α) G
  have gsub : G ⊆ F := subset_insert _ _
  have closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F := by
    intro A ha B hb
    rcases mem_insert.mp ha with rfl|ha
    · simpa using hb
    rcases mem_insert.mp hb with rfl|hb
    · simpa using gsub ha
    exact gsub (gu A ha B hb)
  let sig := fun a : α => F.filter fun A => a ∈ A
  let U := F.powerset.filter fun v => v.Nonempty ∧ ∃ a : α, sig a = v
  let n := Fintype.card (↥U)
  let e : Fin n ≃ ↥U := (Fintype.equivFin _).symm
  have realises (i : Fin n) : ∃ a : α, sig a = (e i).val :=
    (mem_filter.mp (e i).property).2.2
  choose rep hr using realises
  let enc := fun A : Set α => univ.filter fun i : Fin n => rep i ∈ A
  have em (i : Fin n) (A : Set α) : i ∈ enc A ↔ rep i ∈ A := by simp [enc]
  have coord {a : α} {A : Set α} (ha : a ∈ A) (hA : A ∈ F) :
      ∃ i : Fin n, sig (rep i) = sig a := by
    have hk : sig a ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),
      ⟨A,mem_filter.mpr ⟨hA,ha⟩⟩,a,rfl⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨sig a,hk⟩
    exact ⟨i,by rw [hr,hi]⟩
  have same {a b : α} (h : sig a = sig b) {A : Set α} (hA : A ∈ F) : a ∈ A ↔ b ∈ A := by
    have eq : A ∈ sig a ↔ A ∈ sig b := by rw [h]
    simpa [sig,hA] using eq
  have reflect {A B : Set α} (hA : A ∈ F) (hB : B ∈ F) (h : enc A = enc B) : A ⊆ B := by
    intro a ha
    obtain ⟨i,hi⟩ := coord ha hA
    exact (same hi hB).mp ((em i B).mp (h ▸ (em i A).mpr ((same hi hA).mpr ha)))
  have inj : Set.InjOn enc (F : Set (Set α)) := by
    intro A hA B hB h
    exact Set.Subset.antisymm (reflect hA hB h) (reflect hB hA h.symm)
  let H := F.image enc
  have hu (A B : Set α) : enc (A ∪ B) = enc A ∪ enc B := by ext i; simp [enc]
  have empty : (∅ : Finset (Fin n)) ∈ H := by
    apply mem_image.mpr
    exact ⟨∅,mem_insert_self ..,by ext i; simp [enc]⟩
  have closeH : ∀ A ∈ H, ∀ B ∈ H, A ∪ B ∈ H := by
    intro _ ha _ hb
    obtain ⟨A,hAF,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hBF,rfl⟩ := mem_image.mp hb
    rw [← hu]; exact mem_image_of_mem enc (closed A hAF B hBF)
  have nonH : ∃ A ∈ H, A.Nonempty := by
    obtain ⟨A,hA,a,ha⟩ := gn
    obtain ⟨i,hi⟩ := coord ha (gsub hA)
    exact ⟨enc A,mem_image_of_mem enc (gsub hA),i,(em i A).mpr ((same hi (gsub hA)).mpr ha)⟩
  have cover (i : Fin n) : ∃ A ∈ H, i ∈ A := by
    obtain ⟨A,ha⟩ := (mem_filter.mp (e i).property).2.1
    rw [← hr] at ha
    obtain ⟨hA,hmem⟩ := mem_filter.mp ha
    exact ⟨enc A,mem_image_of_mem enc hA,(em i A).mpr hmem⟩
  have sep (i j : Fin n) (hij : i ≠ j) :
      ∃ A ∈ H, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A) := by
    by_contra! h
    apply hij
    apply e.injective
    apply Subtype.ext
    rw [← hr, ← hr]
    ext A
    by_cases ha : A ∈ F
    · have hm := h (enc A) (mem_image_of_mem enc ha)
      simp only [em] at hm
      simp [sig,ha]; tauto
    · simp [sig,ha]
  obtain ⟨i,hi⟩ := finite_case R H empty closeH nonH cover sep
  have image_eq : H.filter (i ∈ ·) = (F.filter (fun A => rep i ∈ A)).image enc := by
    ext B; simp only [H,mem_filter,mem_image]; constructor
    · rintro ⟨⟨A,ha,rfl⟩,hiA⟩; exact ⟨A,⟨ha,(em i A).mp hiA⟩,rfl⟩
    · rintro ⟨A,⟨ha,hiA⟩,rfl⟩; exact ⟨⟨A,ha,rfl⟩,(em i A).mpr hiA⟩
  have eqG : F.filter (fun A => rep i ∈ A) = G.filter (fun A => rep i ∈ A) := by
    ext A
    simp only [mem_filter]
    constructor
    · rintro ⟨ha, hx⟩
      rcases mem_insert.mp ha with h|h
      · subst A; exact False.elim hx
      · exact ⟨h,hx⟩
    · rintro ⟨ha,hx⟩; exact ⟨gsub ha,hx⟩
  rw [image_eq, card_image_of_injOn (inj.mono (filter_subset ..))] at hi
  change (F.image enc).card ≤ _ at hi
  rw [card_image_of_injOn inj,eqG] at hi
  exact ⟨rep i,(card_le_card gsub).trans hi⟩

end FranklReduction

-- Incidence signatures preserve every member and every incidence frequency.
-- The stated reduction is due to @Oceanswave.
theorem OMA.solution : OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro R α G hUnion hNonempty _ _
  exact FranklReduction.transfer R α G hUnion hNonempty
