import OMAStatements.S_mo_425894

open Ordinal Cardinal
open OMA.S_mo_425894

namespace OMA.P_mo_425894

universe u

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

private lemma rank_lt {x y : α} : rank x < rank y ↔ x < y :=
  Ordinal.typein_lt_typein _

private lemma rank_injective : Function.Injective (rank : α → Ordinal.{u}) :=
  Ordinal.typein_injective _

private lemma cut_type (I : Set α) (z : I) :
    typeLT ({x ∈ I | x < z.val} : Set α) = rank z := by
  let e : ({x ∈ I | x < z.val} : Set α) ≃o {x : I // x < z} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr.trans (Ordinal.type_subrel (· < ·) z)

private lemma subset_type (I : Set α) {β : Ordinal.{u}} (h : β ≤ typeLT I) :
    ∃ K : Set α, K ⊆ I ∧ typeLT K = β := by
  rcases lt_or_eq_of_le h with hlt | heq
  · obtain ⟨z, hz⟩ := Ordinal.typein_surj (α := I) (· < ·) hlt
    exact ⟨{x ∈ I | x < z.val}, fun _ hx => hx.1, (cut_type I z).trans hz⟩
  · exact ⟨I, Set.Subset.rfl, heq.symm⟩

omit [WellFoundedLT α] in
private lemma club_tail {C : Set α} (hC : Club C) (b : α) :
    Club {x ∈ C | b < x} := by
  constructor
  · intro x
    obtain ⟨y, hy, hxy⟩ := hC.1 (max x b)
    exact ⟨y, ⟨hy, (le_max_right _ _).trans_lt hxy⟩, (le_max_left _ _).trans_lt hxy⟩
  · intro a I hI ha
    obtain ⟨x, hx⟩ := ha.1
    exact ⟨hC.2 a I (fun _ hy => (hI hy).1) ha, (hI hx).2.trans (ha.2.1 hx)⟩

private def Diff (W : α → Set α) (x y d : α) : Prop :=
  d < x ∧ 0 < rank d ∧ ¬ (d ∈ W x ↔ d ∈ W y)

private noncomputable def pairColor (W : α → Set α) (x y : α) : Ordinal.{u} :=
  by
    classical
    exact if h : ∃ d, Diff W x y d then rank (Classical.choose h) else 0

private lemma pairColor_bound (W : α → Set α) (x y : α) :
    pairColor W x y ≤ rank x ∧ (0 < rank x → pairColor W x y < rank x) := by
  classical
  unfold pairColor
  split_ifs with h
  · have hlt := rank_lt.mpr (Classical.choose_spec h).1
    exact ⟨hlt.le, fun _ => hlt⟩
  · exact ⟨zero_le, id⟩

private lemma pairColor_nonzero {W : α → Set α} {x y : α}
    (h : pairColor W x y ≠ 0) : ∃ d, Diff W x y d ∧ rank d = pairColor W x y := by
  classical
  unfold pairColor at *
  split_ifs at h ⊢ with hd
  · exact ⟨Classical.choose hd, Classical.choose_spec hd, rfl⟩
  · contradiction

private lemma pairColor_zero {W : α → Set α} {x y : α}
    (h : pairColor W x y = 0) {d : α} (hd : d < x) (hp : 0 < rank d) :
    d ∈ W x ↔ d ∈ W y := by
  classical
  by_contra hne
  have hex : ∃ v, Diff W x y v := ⟨d, hd, hp, hne⟩
  rw [pairColor, dif_pos hex] at h
  exact (Classical.choose_spec hex).2.1.ne' h

private noncomputable def singleColor (W : α → Set α) (x : α) : Ordinal.{u} :=
  if typeLT (W x) < rank x then typeLT (W x) else 0

private lemma singleColor_bound (W : α → Set α) (x : α) :
    singleColor W x ≤ rank x ∧ (0 < rank x → singleColor W x < rank x) := by
  unfold singleColor
  split_ifs with h
  · exact ⟨h.le, fun _ => h⟩
  · exact ⟨zero_le, id⟩

private noncomputable def color (W : α → Set α) (s : Finset α) : Ordinal.{u} :=
  if h : s.Nonempty then
    if s.card = 1 then singleColor W (s.min' h)
    else if s.card = 2 then pairColor W (s.min' h) (s.max' h)
    else 0
  else 0

private lemma color_bound (W : α → Set α) (s : Finset α) (hs : s.Nonempty) :
    color W s ≤ rank (s.min' hs) ∧
      (0 < rank (s.min' hs) → color W s < rank (s.min' hs)) := by
  rw [color, dif_pos hs]
  split_ifs
  · apply singleColor_bound
  · apply pairColor_bound
  · exact ⟨zero_le, id⟩

private lemma color_regressive {κ : Cardinal.{u}} (hκ : 0 < κ.ord)
    (W : Points κ → Set (Points κ)) : Regressive κ (color W) := by
  constructor
  · intro s
    by_cases hs : s.Nonempty
    · exact (color_bound W s hs).1.trans_lt (Ordinal.typein_lt_self (s.min' hs))
    · simpa [color, hs] using hκ
  · intro s hpos x hx
    let hs : s.Nonempty := ⟨x, hx⟩
    have hmin := (color_bound W s hs).2 (hpos _ (Finset.min'_mem s hs))
    have hle : rank (s.min' hs) ≤ rank x :=
      le_of_not_gt fun h => (not_lt_of_ge (Finset.min'_le s x hx)) (rank_lt.mp h)
    exact hmin.trans_le hle

private lemma color_single (W : α → Set α) (x : α) :
    color W {x} = singleColor W x := by
  simp [color]

private lemma color_pair [DecidableEq α] (W : α → Set α) {x y : α} (hxy : x < y) :
    color W {x, y} = pairColor W x y := by
  rw [color, dif_pos (Finset.insert_nonempty _ _), Finset.card_pair hxy.ne]
  have hs : ({x, y} : Finset α).Nonempty := Finset.insert_nonempty _ _
  have hmin : ({x, y} : Finset α).min' hs = x := by
    apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
    apply Finset.le_min'
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    · simpa only [Finset.mem_singleton.mp hz] using hxy.le
  have hmax : ({x, y} : Finset α).max' hs = y := by
    apply le_antisymm _ (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    apply Finset.max'_le
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hxy.le
    · simp only [Finset.mem_singleton.mp hz, le_rfl]
  simp [hmin, hmax]

private lemma coherent_of_homogeneous (W : α → Set α) {J : Set α}
    (hJ : Homogeneous (color W) J) {x y z : α} (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J)
    (hxy : x < y) (hyz : y < z) : pairColor W x y = 0 := by
  classical
  have hpair : ∀ {a b c d : α}, a ∈ J → b ∈ J → c ∈ J → d ∈ J →
      a < b → c < d → pairColor W a b = pairColor W c d := by
    intro a b c d ha hb hc hd hab hcd
    rw [← color_pair W hab, ← color_pair W hcd]
    apply hJ {a, b} {c, d}
    · simpa only [Finset.coe_pair] using Set.pair_subset ha hb
    · simpa only [Finset.coe_pair] using Set.pair_subset hc hd
    · rw [Finset.card_pair hab.ne, Finset.card_pair hcd.ne]
  have h₁ := hpair hx hy hy hz hxy hyz
  have h₂ := hpair hx hy hx hz hxy (hxy.trans hyz)
  by_contra hn
  obtain ⟨dxy, hdxy, hrxy⟩ := pairColor_nonzero hn
  obtain ⟨dyz, hdyz, hryz⟩ := pairColor_nonzero (h₁ ▸ hn)
  obtain ⟨dxz, hdxz, hrxz⟩ := pairColor_nonzero (h₂ ▸ hn)
  have hdy : dxy = dyz := rank_injective (hrxy.trans (h₁.trans hryz.symm))
  have hdz : dxy = dxz := rank_injective (hrxy.trans (h₂.trans hrxz.symm))
  subst dyz
  subst dxz
  have hxy' := hdxy.2.2
  have hyz' := hdyz.2.2
  have hxz' := hdxz.2.2
  tauto

lemma solve (κ : Cardinal.{u}) (hκ : TwoWeaklyErdos κ)
    (β : Ordinal.{u}) (hβ : β < κ.ord) : IsErdos κ β := by
  classical
  intro f C hf hC
  by_contra hnone
  let b : Points κ := Ordinal.enum (α := Points κ) (· < ·)
    ⟨β, by simpa using hβ⟩
  have hb : rank b = β := Ordinal.typein_enum _ _
  let D := {x ∈ C | b < x}
  have hD : Club D := club_tail hC b
  have hshort : ∀ I : Set (Points κ), I ⊆ D → Homogeneous f I → typeLT I < β := by
    intro I hI hH
    by_contra hn
    obtain ⟨K, hKI, hK⟩ := subset_type I (le_of_not_gt hn)
    exact hnone ⟨K, hKI.trans (fun _ hx => (hI hx).1),
      fun s t hs ht hst => hH s t (hs.trans hKI) (ht.trans hKI) hst, hK⟩
  have hw : ∀ x : Points κ, ∃ I : Set (Points κ), x ∈ trace f D →
      I ⊆ D ∧ CofinalBelow I x ∧ typeLT I < β := by
    intro x
    by_cases hx : x ∈ trace f D
    · obtain ⟨I, hI, hc, hh⟩ := hx
      exact ⟨I, fun _ => ⟨hI, hc, hshort I hI hh⟩⟩
    · exact ⟨∅, fun hx' => (hx hx').elim⟩
  choose W hW using hw
  have hWpos : ∀ x ∈ trace f D, ∀ d ∈ W x, 0 < rank d := by
    intro x hx d hd
    exact (zero_le : 0 ≤ β).trans_lt (hb ▸ rank_lt.mpr ((hW x hx).1 hd).2)
  have hWshort : ∀ x ∈ trace f D, typeLT (W x) < rank x := by
    intro x hx
    obtain ⟨d, hd⟩ := (hW x hx).2.1.1
    have hbd : b < d := ((hW x hx).1 hd).2
    have hdx : d < x := (hW x hx).2.1.2.1 hd
    exact (hW x hx).2.2.trans (hb ▸ rank_lt.mpr (hbd.trans hdx))
  obtain ⟨a, J, hJ, hcof, hhom⟩ :=
    hκ f (color W) D hf (color_regressive ((zero_le : 0 ≤ β).trans_lt hβ) W) hD
  obtain ⟨x, hx⟩ := hcof.1
  obtain ⟨y, hy, hxy⟩ := hcof.2.2 x (hcof.2.1 hx)
  obtain ⟨z, hz, hyz⟩ := hcof.2.2 y (hcof.2.1 hy)
  have heq : typeLT (W x) = typeLT (W y) := by
    have h := hhom {x} {y} (by simpa using hx) (by simpa using hy) (by simp)
    simpa [color_single, singleColor, hWshort x (hJ hx), hWshort y (hJ hy)] using h
  have hzero := coherent_of_homogeneous W hhom hx hy hz hxy hyz
  obtain ⟨q, hq, hxq⟩ := (hW y (hJ hy)).2.1.2.2 x hxy
  have hsub : W x ⊆ {d ∈ W y | d < q} := by
    intro d hd
    have hdx : d < x := (hW x (hJ hx)).2.1.2.1 hd
    exact ⟨(pairColor_zero hzero hdx (hWpos x (hJ hx) d hd)).mp hd, hdx.trans hxq⟩
  have hlt : typeLT (W x) < typeLT (W y) := by
    have hle := Ordinal.type_mono hsub
    have hcut := cut_type (W y) ⟨q, hq⟩
    exact (hle.trans_eq hcut).trans_lt (Ordinal.typein_lt_type _ _)
  exact hlt.ne heq

end OMA.P_mo_425894

theorem OMA.solution : type_of% @OMA.S_mo_425894.main := by
  intro κ _ hκ β hβ
  exact OMA.P_mo_425894.solve κ hκ β hβ
