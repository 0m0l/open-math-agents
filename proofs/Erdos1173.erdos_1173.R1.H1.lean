import OMAReductions.R_Erdos1173_erdos_1173_R1

/-!
# Erdős 1173, reduction R1, step H1: the small-image case

The regular case of Hajnal's set mapping theorem, proved directly. Let `κ` be a regular
cardinal, `lam < κ`, and `f : V → Set V` with `#V = κ` and every image of size below `lam`.
Choose, by recursion along a well-order of size `lam`, a maximal free subset `F ξ` of the
complement of all earlier layers and of everything they point at. If no layer has size `κ`,
regularity leaves a point `x` outside all layers and their images; by maximality `f x` meets
every layer, and the layers are pairwise disjoint, so `f x` has at least `lam` elements.

For the step itself: a cardinal below `ℵ_ω` is below some `ℵ_n`, and `ℵ_{ω+1}` is regular, so
`ℵ_{ω+1}` many of the points have an image of size below one fixed `ℵ_n`; the theorem is
applied to the map restricted to those points.
-/

open Cardinal Ordinal Set

namespace HJ

universe u

variable {V : Type u}

def Free (f : V → Set V) (Y : Set V) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → b ∉ f a

/-- The set together with everything its members point at. -/
def Nb (f : V → Set V) (Y : Set V) : Set V := Y ∪ ⋃ y : Y, f y.1

lemma exists_max_free (f : V → Set V) (X : Set V) :
    ∃ Y : Set V, Y ⊆ X ∧ Free f Y ∧ ∀ Z : Set V, Y ⊆ Z → Z ⊆ X → Free f Z → Z ⊆ Y := by
  obtain ⟨m, hm⟩ := zorn_subset {Y : Set V | Y ⊆ X ∧ Free f Y} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · exact sUnion_subset fun s hs => (hc hs).1
    · intro a ha b hb hab
      obtain ⟨s, hs, has⟩ := ha
      obtain ⟨t, ht, hbt⟩ := hb
      rcases hchain.total hs ht with h | h
      · exact (hc ht).2 a (h has) b hbt hab
      · exact (hc hs).2 a has b (h hbt) hab)
  exact ⟨m, hm.prop.1, hm.prop.2, fun Z hYZ hZX hZ => hm.le_of_ge ⟨hZX, hZ⟩ hYZ⟩

noncomputable def pick (f : V → Set V) (X : Set V) : Set V :=
  Classical.choose (exists_max_free f X)

lemma pick_spec (f : V → Set V) (X : Set V) :
    pick f X ⊆ X ∧ Free f (pick f X) ∧
      ∀ Z : Set V, pick f X ⊆ Z → Z ⊆ X → Free f Z → Z ⊆ pick f X :=
  Classical.choose_spec (exists_max_free f X)

noncomputable def layer (f : V → Set V) (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] :
    ι → Set V :=
  wellFounded_lt.fix (C := fun _ => Set V)
    (fun ξ ih => pick f (⋃ η : {η : ι // η < ξ}, Nb f (ih η.1 η.2))ᶜ)

lemma layer_eq (f : V → Set V) (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] (ξ : ι) :
    layer f ι ξ = pick f (⋃ η : {η : ι // η < ξ}, Nb f (layer f ι η.1))ᶜ :=
  WellFounded.fix_eq _ _ ξ

theorem hajnal_regular (f : V → Set V) (κ lam : Cardinal.{u})
    (hκ : κ.IsRegular) (hV : #V = κ) (hlam : lam < κ) (hf : ∀ x, #(f x) < lam) :
    ∃ Y : Set V, Free f Y ∧ #Y = κ := by
  classical
  let ι : Type u := lam.ord.ToType
  have hι : #ι = lam := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  let F : ι → Set V := layer f ι
  have hF (ξ : ι) := pick_spec f (⋃ η : {η : ι // η < ξ}, Nb f (F η.1))ᶜ
  have hFeq (ξ : ι) : F ξ = pick f (⋃ η : {η : ι // η < ξ}, Nb f (F η.1))ᶜ := layer_eq f ι ξ
  by_cases hbig : ∃ ξ, #(F ξ) = κ
  · obtain ⟨ξ, hξ⟩ := hbig
    refine ⟨F ξ, ?_, hξ⟩
    rw [hFeq]; exact (hF ξ).2.1
  exfalso
  have hsmall (ξ : ι) : #(F ξ) < κ :=
    lt_of_le_of_ne (hV ▸ mk_set_le (F ξ)) fun h => hbig ⟨ξ, h⟩
  have hNb (ξ : ι) : #(Nb f (F ξ)) < κ := by
    refine lt_of_le_of_lt (mk_union_le _ _) (add_lt_of_lt hκ.aleph0_le (hsmall ξ) ?_)
    exact (card_iUnion_lt_iff_forall_of_isRegular hκ (hsmall ξ)).2 fun y => (hf y.1).trans hlam
  have hW : #(⋃ ξ, Nb f (F ξ) : Set V) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hκ (hι ▸ hlam)).2 hNb
  obtain ⟨x, hx⟩ : ∃ x, x ∉ (⋃ ξ, Nb f (F ξ) : Set V) := by
    by_contra h
    push Not at h
    have : (⋃ ξ, Nb f (F ξ) : Set V) = Set.univ := eq_univ_of_forall h
    rw [this, mk_univ, hV] at hW
    exact lt_irrefl _ hW
  have hxN (ξ : ι) : x ∉ Nb f (F ξ) := fun h => hx (mem_iUnion.2 ⟨ξ, h⟩)
  have key (ξ : ι) : ∃ b, b ∈ F ξ ∧ b ∈ f x := by
    have hxF : x ∉ F ξ := fun h => hxN ξ (Or.inl h)
    have hsub : insert x (F ξ) ⊆ (⋃ η : {η : ι // η < ξ}, Nb f (F η.1))ᶜ := by
      intro z hz
      rcases hz with rfl | hz
      · intro h
        obtain ⟨η, hη⟩ := mem_iUnion.1 h
        exact hxN η.1 hη
      · have := (hF ξ).1
        rw [← hFeq] at this
        exact this hz
    have hnot : ¬ Free f (insert x (F ξ)) := by
      intro hfree
      have h3 := (hF ξ).2.2 (insert x (F ξ)) (by rw [← hFeq]; exact subset_insert _ _) hsub hfree
      rw [← hFeq] at h3
      exact hxF (h3 (mem_insert _ _))
    have hfreeF : Free f (F ξ) := by rw [hFeq]; exact (hF ξ).2.1
    unfold Free at hnot
    push Not at hnot
    obtain ⟨a, ha, b, hb, hab, hba⟩ := hnot
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact ⟨b, hb, hba⟩
    · rcases hb with rfl | hb
      · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨a, ha⟩, hba⟩)) (hxN ξ)
      · exact absurd hba (hfreeF a ha b hb hab)
  choose g hgF hgf using key
  have hlt (η ξ : ι) (h : η < ξ) : g η ≠ g ξ := by
    intro heq
    have h1 : g ξ ∈ (⋃ η : {η : ι // η < ξ}, Nb f (F η.1))ᶜ := by
      have := (hF ξ).1
      rw [← hFeq] at this
      exact this (hgF ξ)
    exact h1 (mem_iUnion.2 ⟨⟨η, h⟩, Or.inl (heq ▸ hgF η)⟩)
  have hinj : Function.Injective (fun ξ : ι => (⟨g ξ, hgf ξ⟩ : f x)) := by
    intro η ξ h
    have h' : g η = g ξ := congrArg Subtype.val h
    rcases lt_trichotomy η ξ with h1 | h1 | h1
    · exact absurd h' (hlt η ξ h1)
    · exact h1
    · exact absurd h'.symm (hlt ξ η h1)
  have := mk_le_of_injective hinj
  rw [hι] at this
  exact lt_irrefl _ (lt_of_le_of_lt this (hf x))

end HJ

theorem OMA.solution : OMA.R_Erdos1173_erdos_1173_R1.H1 := by
  intro f hA
  have hreg : (ℵ_ (ω + 1 : Ordinal.{0})).IsRegular := Cardinal.isRegular_aleph_add_one ω
  have hT : #(ω_ (ω + 1 : Ordinal.{0})).ToType = ℵ_ (ω + 1) := by
    rw [mk_toType, Ordinal.card_omega]
  have hcov : {α | #(f α) < ℵ_ ω} ⊆ ⋃ n : ℕ, {α | #(f α) < ℵ_ (n : Ordinal.{0})} := by
    intro α hα
    have hα' : #(f α) < ℵ_ ω := hα
    rw [Cardinal.aleph_limit Ordinal.isSuccLimit_omega0] at hα'
    haveI : Nonempty (Iio (ω : Ordinal.{0})) := ⟨⟨0, Ordinal.omega0_pos⟩⟩
    obtain ⟨a, ha⟩ := (lt_ciSup_iff Cardinal.bddAbove_of_small).1 hα'
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 a.2
    exact mem_iUnion.2 ⟨n, by simpa [hn] using ha⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, #{α | #(f α) < ℵ_ (n : Ordinal.{0})} = ℵ_ (ω + 1) := by
    by_contra hno
    push Not at hno
    have hlt : #(⋃ n : ℕ, {α | #(f α) < ℵ_ (n : Ordinal.{0})} :
        Set (ω_ (ω + 1 : Ordinal.{0})).ToType) < ℵ_ (ω + 1) := by
      refine (card_iUnion_lt_iff_forall_of_isRegular hreg ?_).2 fun n =>
        lt_of_le_of_ne (hT ▸ mk_set_le _) (hno n)
      rw [Cardinal.mk_nat]
      exact lt_of_le_of_lt (Cardinal.aleph0_le_aleph ω) (Cardinal.aleph_lt_aleph.2 (by simp))
    have := lt_of_le_of_lt (mk_le_mk_of_subset hcov) hlt
    rw [hA] at this
    exact lt_irrefl _ this
  obtain ⟨Y, hfree, hY⟩ := HJ.hajnal_regular
    (V := {α : (ω_ (ω + 1 : Ordinal.{0})).ToType | #(f α) < ℵ_ (n : Ordinal.{0})})
    (fun a => Subtype.val ⁻¹' f a.1) (ℵ_ (ω + 1)) (ℵ_ (n : Ordinal.{0})) hreg hn
    (Cardinal.aleph_lt_aleph.2 ((Ordinal.natCast_lt_omega0 n).trans (by simp)))
    (fun a => lt_of_le_of_lt (mk_preimage_of_injective _ _ Subtype.val_injective) a.2)
  refine ⟨Subtype.val '' Y, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hfree a ha b hb fun h => hab (congrArg Subtype.val h)
  · rw [mk_image_eq Subtype.val_injective, hY]
