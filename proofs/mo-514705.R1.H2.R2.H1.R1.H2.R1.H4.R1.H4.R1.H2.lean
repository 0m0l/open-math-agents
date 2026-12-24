import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Port of the merged repository files UnionClosed.union_closed.variants.family_card.R1 and .R1.H2
namespace OMA.UnionClosed
abbrev IsUnionClosed {n : Type*} [DecidableEq n] (A : Finset (Finset n)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A
end OMA.UnionClosed

namespace OMA.R_UnionClosed_union_closed_variants_family_card_R1
open Finset UnionClosed
open scoped Classical

/-- The twelve-element theorem, restricted to finite ordinal ground sets. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m ≤ 12 → ∀ F : Finset (Finset (Fin m)),
  F ≠ {∅} → IsUnionClosed F → (∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card)

/-- The structural incidence estimate from Roberts and Simpson. The exceptional
sets are the ground set and the maximal sets omitting each coordinate. -/
def H2 : Prop := ∀ m n : ℕ, 12 < m → ∀ F : Finset (Finset (Fin m)),
  (∀ i, ∃ X ∈ F, i ∈ X) → (Function.Injective (fun i : Fin m => F.filter (i ∈ ·))) → IsUnionClosed F → F.card = 2*n+1 →
  (∀ i, (F.filter (i ∈ ·)).card ≤ n) → (∃ i, (F.filter (i ∈ ·)).card = n) →
  (∀ B ⊆ F, B.card < F.card → B ≠ {∅} → IsUnionClosed B → (∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card)) →
  ∃ x : Fin m, (F.filter (x ∈ ·)).card = n ∧ ∃ C ⊆ F, m ≤ n ∧
    ((F.filter (x ∉ ·)) ∩ C).card ≤ 1 ∧ ∀ y, ((F \ C).filter (y ∈ ·)).card ≤ n-m

lemma normalize {α : Type*} [DecidableEq α] [Nonempty α]
    (F : Finset (Finset α)) (hnt : F ≠ {∅}) (hc : IsUnionClosed F)
    (go : ∀ m : ℕ, 0 < m → ∀ B : Finset (Finset (Fin m)),
      B.card = F.card → B ≠ {∅} → IsUnionClosed B → (∀ i, ∃ X ∈ B, i ∈ X) → (Function.Injective (fun i : Fin m => B.filter (i ∈ ·))) → (∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card)) :
    (∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card) := by
  classical
  by_cases zero : F = ∅
  · subst F; exact ⟨Classical.arbitrary α,by simp⟩
  have someSet : ∃ S ∈ F, S.Nonempty := by
    by_contra! empty
    apply hnt
    apply (Finset.nonempty_iff_ne_empty.mpr zero).subset_singleton_iff.mp
    intro S hS
    exact mem_singleton.mpr (empty S hS)
  let T := F.biUnion id
  let col (i : α) := F.filter (i ∈ ·)
  let P := T.image col
  let m := P.card
  let e : Fin m ≃ ↥P := (Fintype.equivFinOfCardEq (by simp [m])).symm
  have rep (i : Fin m) : ∃ a ∈ T, col a = (e i).val := mem_image.mp (e i).property
  choose f fmem feq using rep
  have same (i : Fin m) (a : α) (h : col a = (e i).val)
      (X : Finset α) (hx : X ∈ F) : a ∈ X ↔ f i ∈ X := by
    have t : X ∈ col a ↔ X ∈ col (f i) := by rw [h,feq]
    simpa [col,hx] using t
  let pull (X : Finset α) := univ.filter (fun i : Fin m => f i ∈ X)
  let B := F.image pull
  have pmem (X : Finset α) (i : Fin m) : i ∈ pull X ↔ f i ∈ X := by simp [pull]
  have sub (X : Finset α) (hx : X ∈ F) : X ⊆ T :=
    fun _ ha => mem_biUnion.mpr ⟨X,hx,ha⟩
  have inj : Set.InjOn pull (F : Set (Finset α)) := by
    intro X hx Y hy eq
    ext a
    by_cases ha : a ∈ T
    · let p : ↥P := ⟨col a,mem_image_of_mem _ ha⟩
      let i := e.symm p
      have h : col a = (e i).val := by simp [i,p]
      rw [same i a h X hx,same i a h Y hy,← pmem X,← pmem Y,eq]
    · have nx : a ∉ X := fun h => ha (sub X hx h)
      have ny : a ∉ Y := fun h => ha (sub Y hy h)
      simp [nx,ny]
  have bc : B.card = F.card := card_image_of_injOn inj
  have bclosed : IsUnionClosed B := by
    intro U hu V hv
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hu
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hv
    refine mem_image.mpr ⟨X∪Y,hc _ hX _ hY,?_⟩
    ext; simp [pull]
  have ba : (∀ i, ∃ X ∈ B, i ∈ X) := by
    intro i
    obtain ⟨X,hX,hi⟩ := mem_biUnion.mp (fmem i)
    exact ⟨pull X,mem_image_of_mem _ hX,(pmem _ _).mpr hi⟩
  obtain ⟨X,hX,a,ha⟩ := someSet
  have hm : 0 < m := Finset.card_pos.mpr ⟨col a,mem_image_of_mem _ (sub X hX ha)⟩
  have bn : B ≠ {∅} := by
    intro h
    obtain ⟨U,hu,hi⟩ := ba ⟨0,hm⟩
    have := mem_singleton.mp (h ▸ hu)
    subst U; simp at hi
  have bs : (Function.Injective (fun i : Fin m => B.filter (i ∈ ·))) := by
    intro i j eq
    change B.filter (i ∈ ·) = B.filter (j ∈ ·) at eq
    apply e.injective
    apply Subtype.ext
    rw [← feq i,← feq j]
    ext X
    by_cases hx : X ∈ F
    · have hb : pull X ∈ B := mem_image_of_mem _ hx
      have t : pull X ∈ B.filter (i ∈ ·) ↔ pull X ∈ B.filter (j ∈ ·) := by rw [eq]
      simpa [col,hx,hb,pmem] using t
    · simp [col,hx]
  obtain ⟨i,hi⟩ := go m hm B bc bn bclosed ba bs
  have eqf : B.filter (i ∈ ·) = (F.filter (f i ∈ ·)).image pull := by
    ext U
    constructor
    · intro hU
      obtain ⟨hU,u⟩ := mem_filter.mp hU
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
      exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hX,(pmem _ _).mp u⟩,rfl⟩
    · intro hU
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hX).1,(pmem _ _).mpr (mem_filter.mp hX).2⟩
  have fi : Set.InjOn pull (↑(F.filter (f i ∈ ·)) : Set (Finset α)) :=
    inj.mono (fun _ hs => (mem_filter.mp hs).1)
  have ff : (B.filter (i ∈ ·)).card = (F.filter (f i ∈ ·)).card := by simp only [eqf,card_image_of_injOn fi]
  exact ⟨f i,by rwa [← bc,← ff]⟩

lemma minimalErase {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) (hn : F.Nonempty) :
    ∃ S ∈ F, F.erase S ≠ {∅} ∧ IsUnionClosed (F.erase S) := by
  classical
  obtain ⟨S,hs,minimal⟩ := F.exists_min_image Finset.card hn
  refine ⟨S,hs,?_,?_⟩
  · intro h
    have he : ∅ ∈ F.erase S := by rw [h]; simp
    have hz := minimal ∅ (mem_erase.mp he).2
    have seq : S = ∅ := card_eq_zero.mp (by simpa using hz)
    exact (mem_erase.mp he).1 seq.symm
  · intro X hx Y hy
    refine mem_erase.mpr ⟨?_,hc X (mem_erase.mp hx).2 Y (mem_erase.mp hy).2⟩
    intro h
    have le : X ⊆ S := h ▸ subset_union_left
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le,(mem_erase.mp hx).1⟩)
    exact (Nat.not_lt_of_ge (minimal X (mem_erase.mp hx).2)) lt

lemma finiteCase (small : H1) (structureBound : H2) (k : ℕ) :
    ∀ m : ℕ, 0 < m → ∀ F : Finset (Finset (Fin m)), F.card = k → k ≤ 50 →
      F ≠ {∅} → IsUnionClosed F → (∃ i, F.card ≤ 2 * (F.filter (i ∈ ·)).card) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d hd F fcard limit nontrivial closed
    let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    apply normalize F nontrivial closed
    intro m hm A size nt hc ha hs
    have sk : A.card = k := size.trans fcard
    by_cases ground : m ≤ 12
    · exact small m hm ground A nt hc
    have recurse (B : Finset (Finset (Fin m))) (_ : B ⊆ A)
        (hlt : B.card < A.card) (hb : B ≠ {∅}) (hbc : IsUnionClosed B) : (∃ i, B.card ≤ 2 * (B.filter (i ∈ ·)).card) :=
      ih B.card (by omega) m hm B rfl (by omega) hb hbc
    by_contra counter
    have strict (i : Fin m) : 2 * (A.filter (i ∈ ·)).card < A.card :=
      lt_of_not_ge (fun h => counter ⟨i,h⟩)
    have ne : A.Nonempty := card_pos.mp (by have := strict ⟨0,hm⟩; omega)
    obtain ⟨S,hS,ent,ec⟩ := minimalErase hc ne
    have eraseCard := card_erase_of_mem hS
    obtain ⟨z,hz⟩ := recurse (A.erase S) (erase_subset _ _) (card_erase_lt_of_mem hS) ent ec
    have mono : ((A.erase S).filter (z ∈ ·)).card ≤ (A.filter (z ∈ ·)).card :=
      card_le_card (filter_subset_filter _ (erase_subset _ _))
    let n := (A.filter (z ∈ ·)).card
    have count : A.card = 2*n+1 := by have := strict z; dsimp [n]; omega
    have maxFreq (i : Fin m) : (A.filter (i ∈ ·)).card ≤ n := by have := strict i; omega
    obtain ⟨x,hx,C,_hC,hwidth,excep,residual⟩ :=
      structureBound m n (by omega) A ha hs hc count maxFreq ⟨z,rfl⟩ recurse
    let D := A.filter (x ∉ ·)
    have parts := card_filter_add_card_filter_not (s := A) (p := fun X => x ∈ X)
    have dcount : D.card = n+1 := by
      change (A.filter (x ∈ ·)).card + D.card = A.card at parts
      omega
    have dnt : D ≠ {∅} := by
      intro eq
      have h1 : D.card = 1 := by rw [eq,card_singleton]
      omega
    have dc : IsUnionClosed D := by
      intro X hX Y hY
      obtain ⟨hX,xX⟩ := mem_filter.mp hX
      obtain ⟨hY,xY⟩ := mem_filter.mp hY
      exact mem_filter.mpr ⟨hc X hX Y hY,by simpa using And.intro xX xY⟩
    obtain ⟨y,hy⟩ := recurse D (filter_subset ..) (by omega) dnt dc
    have cover : D.filter (y ∈ ·) ⊆ ((A \ C).filter (y ∈ ·)) ∪ (D ∩ C) := by
      intro X hX
      obtain ⟨hD,hyX⟩ := mem_filter.mp hX
      by_cases h : X ∈ C
      · exact mem_union_right _ (mem_inter.mpr ⟨hD,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hD).1,h⟩,hyX⟩)
    have upper : (D.filter (y ∈ ·)).card ≤ ((A \ C).filter (y ∈ ·)).card + (D ∩ C).card :=
      (card_le_card cover).trans (card_union_le ..)
    change (D ∩ C).card ≤ 1 at excep
    have := residual y
    omega

end OMA.R_UnionClosed_union_closed_variants_family_card_R1

namespace OMA.UnionClosed50Structure
open Finset UnionClosed
open OMA.R_UnionClosed_union_closed_variants_family_card_R1
open scoped Classical

def freq {α : Type*} (F : Finset (Finset α)) [DecidableEq α] (i : α) : ℕ :=
  (F.filter (i ∈ ·)).card

private theorem unionMember {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) (B : Finset (Finset α)) (sub : B ⊆ F) (hn : B.Nonempty) :
    B.biUnion id ∈ F := by
  induction B using Finset.induction_on with
  | empty => simp at hn
  | @insert X B _ ih =>
    have hx : X ∈ F := sub (mem_insert_self ..)
    by_cases nonempty : B.Nonempty
    · rw [biUnion_insert]
      exact hc _ hx _ (ih (fun _ h => sub (mem_insert_of_mem h)) nonempty)
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
      simpa using hx

/-- Choose a union-irreducible set having a prescribed coordinate, and contained
in a prescribed upper set. If it splits as a union, one factor still qualifies. -/
private theorem basisBelow {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) {U : Finset α} (hU : U ∈ F) {x : α} (hx : x ∈ U) :
    ∃ B ∈ F, x ∈ B ∧ B ⊆ U ∧ IsUnionClosed (F.erase B) := by
  classical
  let K := F.filter (fun B => x ∈ B ∧ B ⊆ U)
  have hK : K.Nonempty := ⟨U,mem_filter.mpr ⟨hU,hx,Subset.rfl⟩⟩
  obtain ⟨B,hB,least⟩ := K.exists_min_image Finset.card hK
  obtain ⟨bF,xb,bu⟩ := mem_filter.mp hB
  refine ⟨B,bF,xb,bu,?_⟩
  intro V hV W hW
  refine mem_erase.mpr ⟨?_,hc _ (mem_erase.mp hV).2 _ (mem_erase.mp hW).2⟩
  intro eq
  have proper (T : Finset α) (hT : T ∈ F.erase B) (tB : T ⊆ B) (xt : x ∈ T) : False := by
    have lc := least T (mem_filter.mpr ⟨(mem_erase.mp hT).2,xt,tB.trans bu⟩)
    exact (mem_erase.mp hT).1 (eq_of_subset_of_card_le tB lc)
  have xvw := mem_union.mp (eq.symm ▸ xb : x ∈ V ∪ W)
  rcases xvw with xv | xw
  · exact proper V hV (eq ▸ subset_union_left) xv
  · exact proper W hW (eq ▸ subset_union_right) xw

private theorem freqErase {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    {B : Finset α} (hb : B ∈ F) {x : α} (hx : x ∈ B) :
    freq (F.erase B) x = freq F x - 1 := by
  classical
  have h : (F.erase B).filter (x ∈ ·) = (F.filter (x ∈ ·)).erase B := by
    ext; simp [and_assoc]
  exact (congrArg Finset.card h).trans (card_erase_of_mem (mem_filter.mpr ⟨hb,hx⟩))

private theorem freqMono {α : Type*} [DecidableEq α] {B F : Finset (Finset α)} (sub : B ⊆ F)
    (x : α) : freq B x ≤ freq F x := card_le_card (filter_subset_filter _ sub)

lemma structural : H2 := by
  classical
  intro m n hm F active sep hc count cap heavy minimal
  change ∀ i, freq F i ≤ n at cap
  change ∃ i, freq F i = n at heavy
  let M (i : Fin m) := (F.filter (i ∉ ·)).biUnion id
  have avoid (i : Fin m) : i ∉ M i := by
    intro hi
    obtain ⟨X,hX,hix⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hX).2 hix
  have inside (i : Fin m) (X : Finset (Fin m)) (hX : X ∈ F) (hi : i ∉ X) : X ⊆ M i :=
    fun _ hy => mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,hi⟩,hy⟩
  have maximal (i : Fin m) : M i ∈ F := by
    apply unionMember hc _ (filter_subset ..)
    apply card_pos.mp
    have parts := card_filter_add_card_filter_not (s := F) (p := fun X => i ∈ X)
    change freq F i + (F.filter (i ∉ ·)).card = F.card at parts
    have := cap i
    omega
  have inj : Function.Injective M := by
    intro i j eq
    apply sep
    ext X
    simp only [mem_filter]
    by_cases hX : X ∈ F
    · simp only [hX,true_and]
      constructor
      · intro hi
        by_contra hj
        exact avoid i (eq.symm ▸ inside j X hX hj hi)
      · intro hj
        by_contra hi
        exact avoid j (eq ▸ inside i X hX hi hj)
    · simp [hX]
  have ground : (univ : Finset (Fin m)) ∈ F := by
    have hn : F.Nonempty := card_pos.mp (by omega)
    have h := unionMember hc F (fun _ h => h) hn
    have eq : F.biUnion id = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨X,hX,hi⟩ := active i
      exact mem_biUnion.mpr ⟨X,hX,hi⟩
    rwa [eq] at h
  let G := univ.image M
  let C : Finset (Finset (Fin m)) := insert univ G
  have gc : G.card = m := by simp [G,card_image_of_injective _ inj]
  have topNot : univ ∉ G := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact avoid i (eq.symm ▸ mem_univ i)
  have sub : C ⊆ F := by
    intro U hu
    rcases mem_insert.mp hu with rfl | h
    · exact ground
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact maximal i
  have cb : C.card = m+1 := by change (insert univ G).card = _; rw [card_insert_of_notMem topNot,gc]
  have enough : 2 ≤ n := by have := card_le_card sub; omega
  have other (z i : Fin m) (hz : freq F z = n) (diff : z ≠ i) : z ∈ M i := by
    by_contra missing
    have dominated : F.filter (z ∈ ·) ⊆ F.filter (i ∈ ·) := by
      intro X hX
      have ⟨hX,hzX⟩ := mem_filter.mp hX
      refine mem_filter.mpr ⟨hX,?_⟩
      by_contra hi
      exact missing (inside i X hX hi hzX)
    have equal := eq_of_subset_of_card_le dominated (show freq F i ≤ freq F z by rw [hz]; exact cap i)
    exact diff (sep equal)
  have cannotErase (i : Fin m) : ¬ IsUnionClosed (F.erase (M i)) := by
    intro eraseClosed
    let E := F.erase (M i)
    have Ecard : E.card = 2*n := by change (F.erase (M i)).card = _; rw [card_erase_of_mem (maximal i),count]; omega
    have Esub : E ⊆ F := erase_subset .. 
    have Eproper : E.card < F.card := by omega
    by_cases hi : freq F i = n
    · obtain ⟨U,hU,iu⟩ := active i
      obtain ⟨B,bF,ib,_,bc⟩ := basisBelow hc hU iu
      have diff : B ≠ M i := fun eq => avoid i (eq ▸ ib)
      have bE : B ∈ E := mem_erase.mpr ⟨diff,bF⟩
      let V := E.erase B
      have vc : IsUnionClosed V := by
        intro X hx Y hy
        have ⟨nx,hxE⟩ := mem_erase.mp hx
        have ⟨ny,hyE⟩ := mem_erase.mp hy
        have v1 := eraseClosed X hxE Y hyE
        have v2 := bc X (mem_erase.mpr ⟨nx,Esub hxE⟩) Y (mem_erase.mpr ⟨ny,Esub hyE⟩)
        exact mem_erase.mpr ⟨(mem_erase.mp v2).1,v1⟩
      have vcard : V.card = 2*n-1 := by change (E.erase B).card = _; rw [card_erase_of_mem bE,Ecard]
      have nt : V ≠ {∅} := by
        intro eq
        have : V.card = 1 := by rw [eq,card_singleton]
        omega
      obtain ⟨z,hz⟩ := minimal V ((erase_subset B E).trans Esub) (by omega) nt vc
      change V.card ≤ 2*freq V z at hz
      have vb : freq V z ≤ freq E z := freqMono (erase_subset ..) z
      have ef : freq E z ≤ freq F z := freqMono Esub z
      have zfull : freq F z = n := by have := cap z; omega
      by_cases iz : z = i
      · subst z
        have h : freq V i = freq E i-1 := freqErase E bE ib
        omega
      · have h : freq E z = freq F z-1 := freqErase F (maximal i) (other z i zfull iz)
        omega
    · have nt : E ≠ {∅} := by
        intro eq
        have : E.card = 1 := by rw [eq,card_singleton]
        omega
      obtain ⟨z,hz⟩ := minimal E Esub Eproper nt eraseClosed
      change E.card ≤ 2*freq E z at hz
      have ef : freq E z ≤ freq F z := freqMono Esub z
      have zfull : freq F z = n := by have := cap z; omega
      have diff : z ≠ i := fun eq => hi (eq ▸ zfull)
      have h : freq E z = freq F z-1 := freqErase F (maximal i) (other z i zfull diff)
      omega
  let D := F \ C
  obtain ⟨y,_,highest⟩ := univ.exists_max_image (freq D) (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
  have alldiff (i : Fin m) (diff : y ≠ i) : y ∈ M i := by
    by_contra absent
    have dom (X : Finset (Fin m)) (hX : X ∈ F) (hy : y ∈ X) : i ∈ X := by
      by_contra hi
      exact absent (inside i X hX hi hy)
    have strictCol : ∃ U ∈ F, i ∈ U ∧ y ∉ U := by
      by_contra! no
      apply diff
      apply sep
      ext U
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,dom U h.1 h.2⟩,fun h => ⟨h.1,no U h.1 h.2⟩⟩
    obtain ⟨U,hU,iu,ny⟩ := strictCol
    obtain ⟨B,bF,ib,bu,bc⟩ := basisBelow hc hU iu
    have yb : y ∉ B := fun hy => ny (bu hy)
    have bd : B ∈ D := by
      apply mem_sdiff.mpr
      refine ⟨bF,?_⟩
      intro h
      rcases mem_insert.mp h with eq | hG
      · exact yb (eq.symm ▸ mem_univ y)
      · obtain ⟨j,_,eq⟩ := mem_image.mp hG
        exact cannotErase j (eq.symm ▸ bc)
    have inc : D.filter (y ∈ ·) ⊆ D.filter (i ∈ ·) := by
      intro X hX
      obtain ⟨hD,hy⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hD,dom X (mem_sdiff.mp hD).1 hy⟩
    have same := eq_of_subset_of_card_le inc (highest i (mem_univ _))
    have h : B ∈ D.filter (y ∈ ·) := same.symm ▸ (mem_filter.mpr ⟨bd,ib⟩ : B ∈ D.filter (i ∈ ·))
    exact yb (mem_filter.mp h).2
  have counted : m ≤ freq C y := by
    let J := (univ.erase y).image M
    have jsub : J ⊆ G := image_subset_image (erase_subset ..)
    have jcount : J.card = m-1 := by
      change ((univ.erase y).image M).card = _
      rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ y),card_univ,Fintype.card_fin]
    have cov : insert univ J ⊆ C.filter (y ∈ ·) := by
      intro X hX
      rcases mem_insert.mp hX with rfl | hj
      · exact mem_filter.mpr ⟨mem_insert_self ..,mem_univ _⟩
      · obtain ⟨i,hi,eq⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_insert_of_mem (jsub hj),eq ▸ alldiff i (mem_erase.mp hi).1.symm⟩
    have hcard := card_le_card cov
    have nj : univ ∉ J := fun h => topNot (jsub h)
    rw [card_insert_of_notMem nj,jcount] at hcard
    change m ≤ (C.filter (y ∈ ·)).card
    omega
  have decomposition : freq D y + freq C y = freq F y := by
    have eq : D.filter (y ∈ ·) = (F.filter (y ∈ ·)) \ (C.filter (y ∈ ·)) := by
      ext; simp [D]; tauto
    exact (congrArg (· + freq C y) (congrArg Finset.card eq)).trans
      (card_sdiff_add_card_eq_card (filter_subset_filter _ sub))
  have bound := cap y
  obtain ⟨x,hx⟩ := heavy
  refine ⟨x,hx,C,sub,by omega,?_,?_⟩
  · have single : (F.filter (x ∉ ·)) ∩ C ⊆ {M x} := by
      intro X hX
      obtain ⟨hno,hC⟩ := mem_inter.mp hX
      have miss := (mem_filter.mp hno).2
      rcases mem_insert.mp hC with rfl | hG
      · exact (miss (mem_univ _)).elim
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hG
        by_cases eq : x = i
        · simp [eq]
        · exact (miss (other x i hx eq)).elim
    simpa using card_le_card single
  · intro z
    have h := highest z (mem_univ _)
    change freq D z ≤ n-m
    omega

end OMA.UnionClosed50Structure


theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro small n F hn hne huc hF
  exact OMA.R_UnionClosed_union_closed_variants_family_card_R1.finiteCase small
    OMA.UnionClosed50Structure.structural F.card n hn F rfl hF hne huc
