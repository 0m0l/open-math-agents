import OMAStatements.S_demark_et_al_disklike_single_restriction
import Mathlib

namespace SingleRestriction

open OMA.S_demark_et_al_disklike_single_restriction

variable {G : Type*} [Group G] {O : TransferSystem G}
  {K H L J : Subgroup G}

private def c (g : G) : Subgroup G ≃o Subgroup G :=
  (MulAut.conj g).mapSubgroup

private lemma c_inv (g : G) : c g⁻¹ = (c g).symm := by
  unfold c
  rw [map_inv]
  rfl

private lemma c_self {g : G} (hg : g ∈ H) : c g H = H :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hg)

private lemma conj_rel (g : G) (h : O.rel K H) : O.rel (c g K) (c g H) :=
  O.conj g h

private lemma rel_inf (hk : O.rel K H) (hl : O.rel L H) : O.rel (K ⊓ L) H :=
  O.trans (O.restrict hk (O.refines hl)) hl

-- A disklike transfer is the restriction of a transfer to the whole group.
private lemma lift_rel (hd : IsDisklike O) (h : O.rel K H) :
    ∃ A, O.rel A ⊤ ∧ A ⊓ H = K := by
  let T : TransferSystem G := {
    rel := fun X Y => ∃ A, O.rel A ⊤ ∧ A ⊓ Y = X
    refines := by
      rintro X Y ⟨A, _, rfl⟩
      exact inf_le_right
    refl := fun X => ⟨⊤, O.refl _, top_inf_eq _⟩
    conj := by
      rintro g X Y ⟨A, ha, rfl⟩
      refine ⟨c g A, ?_, ((c g).map_inf A Y).symm⟩
      simpa only [OrderIso.map_top] using conj_rel g ha
    restrict := by
      rintro X Y Z ⟨A, ha, rfl⟩ hz
      exact ⟨A, ha, by rw [inf_assoc, inf_eq_right.mpr hz]⟩
    trans := by
      rintro X Y Z ⟨A, ha, rfl⟩ ⟨B, hb, rfl⟩
      exact ⟨A ⊓ B, rel_inf ha hb, inf_assoc _ _ _⟩
  }
  obtain ⟨S, hs, hmin⟩ := hd
  exact hmin T (fun X hx => ⟨X, hs X hx, inf_top_eq _⟩) h

private def Good (O : TransferSystem G) (K H : Subgroup G) : Prop :=
  O.rel K H ∧ ∀ J ≤ H, O.rel (K ⊓ J) H → O.rel J H

private lemma good_conj (g : G) (hk : Good O K H) : Good O (c g K) (c g H) := by
  refine ⟨conj_rel g hk.1, ?_⟩
  intro X hx hr
  obtain ⟨Y, rfl⟩ := (c g).surjective X
  rw [← (c g).map_inf] at hr
  have h := conj_rel g⁻¹ hr
  rw [c_inv, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply] at h
  exact conj_rel g (hk.2 Y ((c g).le_iff_le.mp hx) h)

private lemma good_inf (hk : Good O K H) (hl : Good O L H) : Good O (K ⊓ L) H := by
  refine ⟨rel_inf hk.1 hl.1, ?_⟩
  intro X hx hr
  rw [inf_assoc] at hr
  exact hl.2 X hx (hk.2 _ (inf_le_right.trans hx) hr)

private lemma least_normalized [Finite G] (P : Subgroup G → Prop)
    (hne : ∃ X, P X) (hi : ∀ {X Y}, P X → P Y → P (X ⊓ Y))
    (hc : ∀ (g : G), g ∈ J → ∀ {X}, P X → P (c g X)) :
    ∃ A, P A ∧ (∀ X, P X → A ≤ X) ∧ J ≤ Subgroup.normalizer A := by
  obtain ⟨A, ha, hm⟩ := exists_minimal_of_wellFoundedLT P hne
  have least (X) (hx : P X) : A ≤ X :=
    (hm (hi ha hx) inf_le_left).trans inf_le_right
  refine ⟨A, ha, least, ?_⟩
  intro g hg
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change c g A = A
  refine le_antisymm ?_ (least _ (hc g hg ha))
  have h := least _ (hc g⁻¹ (J.inv_mem hg) ha)
  rw [c_inv] at h
  exact (c g).le_symm_apply.mp h

private lemma good_restrict [Finite G] (hd : IsDisklike O) (hk : Good O K H)
    (hl : L ≤ H) : Good O (K ⊓ L) L := by
  refine ⟨O.restrict hk.1 hl, ?_⟩
  intro J hj hr
  rw [inf_assoc, inf_eq_right.mpr hj] at hr
  have hjh := hj.trans hl
  -- The least good source in H is normalized by J.
  obtain ⟨N, hn, hmin, hnorm⟩ := least_normalized (J := J) (fun X => Good O X H)
    ⟨K, hk⟩ (fun hx hy => good_inf hx hy) (by
      intro g hg X hx
      simpa only [c_self (hjh hg)] using good_conj g hx)
  have hnk := hmin K hk
  -- Close N ⊓ J inside H. Its closure A is still normalized by J.
  obtain ⟨A, ⟨ha, hna⟩, hleast, hja⟩ := least_normalized (J := J)
    (fun X => O.rel X H ∧ N ⊓ J ≤ X)
    ⟨N, hn.1, inf_le_left⟩
    (fun hx hy => ⟨rel_inf hx.1 hy.1, le_inf hx.2 hy.2⟩) (by
      intro g hg X hx
      have hgn : c g N = N := Subgroup.mem_normalizer_iff_map_conj_eq.mp (hnorm hg)
      exact ⟨by simpa only [c_self (hjh hg)] using conj_rel g hx.1,
        by simpa only [OrderIso.map_inf, hgn, c_self hg] using (c g).monotone hx.2⟩)
  have han := hleast N ⟨hn.1, inf_le_left⟩
  have hal : A ⊓ L ≤ J := by
    obtain ⟨B, hb, he⟩ := lift_rel hd hr
    have hnb : N ⊓ J ≤ B :=
      (inf_le_inf_right J hnk).trans (he ▸ inf_le_left : K ⊓ J ≤ B)
    have hab := hleast (B ⊓ H)
      ⟨O.restrict hb le_top, le_inf hnb (inf_le_right.trans hjh)⟩
    exact (inf_le_inf_right L (hab.trans inf_le_left)).trans (he.le.trans inf_le_right)
  -- The product J A intersects N in A and L in J.
  have product := Subgroup.coe_mul_of_left_le_normalizer_right J A hja
  have hN : N ⊓ (J ⊔ A) = A := by
    refine le_antisymm ?_ (le_inf han le_sup_right)
    rintro x ⟨hx, hx'⟩
    change x ∈ (↑(J ⊔ A) : Set G) at hx'
    rw [product] at hx'
    obtain ⟨j, hj', a, ha', rfl⟩ := hx'
    exact A.mul_mem (hna ⟨(N.mul_mem_cancel_right (han ha')).mp hx, hj'⟩) ha'
  have hL : (J ⊔ A) ⊓ L = J := by
    refine le_antisymm ?_ (le_inf le_sup_left hj)
    rintro x ⟨hx, hx'⟩
    change x ∈ (↑(J ⊔ A) : Set G) at hx
    rw [product] at hx
    obtain ⟨j, hj', a, ha', rfl⟩ := hx
    exact J.mul_mem hj' (hal ⟨ha', (L.mul_mem_cancel_left (hj hj')).mp hx'⟩)
  have hprod := hn.2 (J ⊔ A) (sup_le hjh (O.refines ha)) (by rwa [hN])
  simpa only [hL] using O.restrict hprod hl

private def system [Finite G] (O : TransferSystem G) (hd : IsDisklike O) :
    TransferSystem G where
  rel := Good O
  refines := fun h => O.refines h.1
  refl H := by
    refine ⟨O.refl H, ?_⟩
    intro X hx hr
    rwa [inf_eq_right.mpr hx] at hr
  conj := by
    intro g K H h
    exact good_conj g h
  restrict := fun h hl => good_restrict hd h hl
  trans := by
    intro L K H hl hk
    refine ⟨O.trans hl.1 hk.1, ?_⟩
    intro J hj hr
    apply hk.2 J hj
    refine O.trans (hl.2 (K ⊓ J) inf_le_left ?_) hk.1
    have h := O.refines hl.1
    rw [← inf_assoc, inf_eq_left.mpr h]
    simpa only [inf_eq_left.mpr (inf_le_left.trans h : L ⊓ J ≤ K)] using
      O.restrict hr (O.refines hk.1)

private lemma compatible [Finite G] (hd : IsDisklike O) : Compatible O (system O hd) := by
  refine ⟨fun _ _ h => h.1, ?_⟩
  intro K J H hj hk hr
  exact hk.2 J hj (O.trans hr hk.1)

end SingleRestriction

open OMA.S_demark_et_al_disklike_single_restriction SingleRestriction

theorem OMA.solution : type_of% @OMA.S_demark_et_al_disklike_single_restriction.main := by
  intro G _ _ O hd K H hk
  constructor
  · rintro ⟨T, ht, h⟩ J hj hr
    exact ht.2 hj.le h hr
  · intro hs
    refine ⟨system O hd, compatible hd, hk, ?_⟩
    intro J hj hr
    rcases hj.eq_or_lt with rfl | hlt
    · exact O.refl _
    · apply hs J hlt
      simpa only [inf_eq_left.mpr (inf_le_left : K ⊓ J ≤ K)] using
        O.restrict hr (O.refines hk)
