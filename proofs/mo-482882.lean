import OMAStatements.S_mo_482882
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.QuotientGroup.Basic

open OMA.S_mo_482882
open Subgroup
open scoped commutatorElement

namespace OMA.P_mo_482882

variable {G H : Type} [Group G] [Group H]

theorem map_center_equiv (e : G ≃* H) :
    (center G).map e.toMonoidHom = center H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact MulEquivClass.apply_mem_center e hy
  · intro hx
    refine ⟨e.symm x, MulEquivClass.apply_mem_center e.symm hx, e.apply_symm_apply x⟩

theorem perfect_of_surjective (f : G →* H) (hf : Function.Surjective f)
    (hp : commutator G = ⊤) : commutator H = ⊤ := by
  have h := map_commutator_eq G f
  rw [hp, map_top_of_surjective f hf, MonoidHom.range_eq_top.mpr hf] at h
  exact h.symm

theorem not_commutative [Nontrivial G] (hp : commutator G = ⊤) :
    ¬ (∀ x y : G, x * y = y * x) := by
  intro hc
  have hz : center G = ⊤ := eq_top_iff.mpr fun x _ => mem_center_iff.mpr fun y => hc y x
  exact top_ne_bot (hp.symm.trans ((commutator_eq_bot_iff_center_eq_top G).mpr hz))

theorem almost_of_simple [IsSimpleGroup G] (hp : commutator G = ⊤) :
    IsAlmostSimpleGroup G := by
  let e : (⊤ : Subgroup G) ≃* G := topEquiv
  have hz : center G = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal
    (center G) inferInstance).resolve_right fun h =>
    not_commutative hp fun x y => mem_center_iff.mp (h ▸ mem_top y : y ∈ center G) x
  refine ⟨⊤, inferInstance, e.isSimpleGroup,
    perfect_of_surjective e.symm.toMonoidHom e.symm.surjective hp, ?_⟩
  rwa [coe_top, centralizer_univ]

theorem quotient_almost (A : Subgroup G) (hp : commutator A = ⊤)
    (hc : centralizer (A : Set G) = centerSubgroup A)
    (hs : IsSimpleGroup (A ⧸ center A)) [A.Normal] [(centerSubgroup A).Normal] :
    IsAlmostSimpleGroup (G ⧸ centerSubgroup A) := by
  let q := QuotientGroup.mk' (centerSubgroup A)
  let f := q.comp A.subtype
  let S := A.map q
  have hr : f.range = S := by
    rw [MonoidHom.range_comp, A.range_subtype]
  have hk : f.ker = center A := by
    ext a
    change q (a : G) = 1 ↔ a ∈ center A
    refine (QuotientGroup.eq_one_iff (a : G)).trans ?_
    exact ⟨fun ⟨b, hb, he⟩ => (Subtype.ext he : b = a) ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
  haveI : IsSimpleGroup (A ⧸ center A) := hs
  haveI : IsSimpleGroup (A ⧸ f.ker) := (QuotientGroup.quotientMulEquivOfEq hk).isSimpleGroup
  have hS : IsSimpleGroup S := hr ▸ (QuotientGroup.quotientKerEquivRange f).symm.isSimpleGroup
  have hP : commutator S = ⊤ := hr ▸
    perfect_of_surjective f.rangeRestrict f.rangeRestrict_surjective hp
  refine ⟨S, inferInstanceAs (A.map q).Normal, hS, hP, eq_bot_iff.mpr ?_⟩
  let K := (centralizer (S : Set (G ⧸ centerSubgroup A))).comap q
  have hKA : ⁅K, A⁆ ≤ centerSubgroup A := by
    apply Subgroup.commutator_le.mpr
    intro k hk a ha
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅k, a⁆ = 1
    rw [map_commutatorElement]
    exact mem_centralizer_iff_commutator_eq_one'.mp hk _ ⟨a, ha, rfl⟩
  have hrot : ⁅⁅K, A⁆, A⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    exact (commutator_mono hKA le_rfl).trans
      (commutator_eq_bot_iff_le_centralizer.mpr hc.ge).le
  have hA : ⁅A, A⁆ = A := by
    rw [← A.map_subtype_commutator, hp, ← MonoidHom.range_eq_map, A.range_subtype]
  have hK : K ≤ centerSubgroup A := by
    have h := commutator_commutator_eq_bot_of_rotate
      (show ⁅⁅A, K⁆, A⁆ = ⊥ by rwa [commutator_comm A K]) hrot
    rw [hA, commutator_comm A K, commutator_eq_bot_iff_le_centralizer, hc] at h
    exact h
  intro x hx
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (centerSubgroup A) x
  exact mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr (hK hx))

end OMA.P_mo_482882

open OMA.P_mo_482882

theorem OMA.solution : type_of% @OMA.S_mo_482882.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _
    let e : (⊤ : Subgroup G) ≃* G := topEquiv
    have hm : centerSubgroup (⊤ : Subgroup G) = center G := map_center_equiv e
    have he := (QuotientGroup.congr _ _ e (map_center_equiv e)).isSimpleGroup_congr
    constructor
    · rintro ⟨_, hp, _, hs⟩
      exact ⟨perfect_of_surjective e.toMonoidHom e.surjective hp, he.mp hs⟩
    · rintro ⟨hp, hs⟩
      refine ⟨inferInstance, perfect_of_surjective e.symm.toMonoidHom e.symm.surjective hp,
        ?_, he.mpr hs⟩
      rw [coe_top, centralizer_univ, hm]
  · intro G _ A hz
    have he := ((QuotientGroup.quotientMulEquivOfEq hz).trans
      (QuotientGroup.quotientBot (G := A))).isSimpleGroup_congr
    have hm : centerSubgroup A = ⊥ := by rw [centerSubgroup, hz, Subgroup.map_bot]
    constructor
    · rintro ⟨hn, hp, hc, hs⟩
      exact ⟨hn, he.mp hs, hp, hc.trans hm⟩
    · rintro ⟨hn, hs, hp, hc⟩
      exact ⟨hn, hp, hc.trans hm.symm, he.mpr hs⟩
  · intro G _ A ⟨hn, hp, hc, hs⟩
    letI : A.Normal := hn
    refine ⟨inferInstanceAs ((center A).map A.subtype).Normal, ?_, ?_⟩
    · rw [← hc]
      exact fun g hg => mem_centralizer_iff.mpr fun a _ => mem_center_iff.mp hg a
    · intro hN
      exact quotient_almost A hp hc hs
  · intro G _ ⟨hp, hs⟩
    letI : IsSimpleGroup (G ⧸ center G) := hs
    have qsurj := QuotientGroup.mk'_surjective (center G)
    haveI : Nontrivial G := qsurj.nontrivial
    exact ⟨not_commutative hp, almost_of_simple
      (perfect_of_surjective (QuotientGroup.mk' (center G)) qsurj hp)⟩
