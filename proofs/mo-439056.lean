import OMAStatements.S_mo_439056
import Mathlib

namespace OMA.MO439056

open OMA.S_mo_439056

def Gd : Digraph Bool := ⟨fun x y => x ≠ y⟩

theorem path_nil {B : Set Bool} {s t : Bool} {p : List Bool} (h : IsPathIn Gd B s t p) :
    p = [] := by
  have hl := h.1.length_le_card
  simp only [List.length_cons, List.length_append, Fintype.card_bool] at hl
  exact List.length_eq_zero_iff.mp (by omega)

theorem two_strong_sub {C : Set Bool} (hC : TwoStrong Gd C) :
    ∀ s ∈ C, ∀ t ∈ C, s = t := by
  intro s hs t ht
  by_contra hst
  obtain ⟨p, q, hpq, -, hp, hq⟩ := hC s hs t ht hst
  exact hpq ((path_nil hp).trans (path_nil hq).symm)

theorem block_single (v : Bool) : IsBlock Gd {v} := by
  refine ⟨Set.singleton_nonempty v, ?_, ?_⟩
  · intro s hs t ht hst
    rw [Set.mem_singleton_iff] at hs ht
    exact absurd (hs.trans ht.symm) hst
  · intro C hC hTS x hx
    have := two_strong_sub hTS x hx v (hC rfl)
    simp [this]

theorem block_eq {B : Set Bool} {v : Bool} (hB : IsBlock Gd B) (hv : v ∈ B) : B = {v} := by
  ext x
  constructor
  · intro hx
    exact two_strong_sub hB.2.1 x hx v hv
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hv

theorem not_shared (v : Bool) : ¬ IsShared Gd v := by
  rintro ⟨B, C, hB, hC, hBC, hvB, hvC⟩
  exact hBC ((block_eq hB hvB).trans (block_eq hC hvC).symm)

theorem graph_bot : blockCutGraph Gd = ⊥ := by
  ext x y
  simp only [SimpleGraph.bot_adj, iff_false]
  cases x with
  | inl B =>
    cases y with
    | inl C => exact fun h => h
    | inr w => exact absurd w.2 (not_shared w.1)
  | inr w => exact absurd w.2 (not_shared w.1)

end OMA.MO439056

open OMA.S_mo_439056 OMA.MO439056 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439056.main) := by
  intro h
  have ht := h Bool Gd ⟨fun a ha => ha rfl⟩ (by
    intro s t
    by_cases hst : s = t
    · exact hst ▸ Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hst)
  have hr := ht.connected.preconnected (Sum.inl ⟨{true}, block_single true⟩)
    (Sum.inl ⟨{false}, block_single false⟩)
  rw [graph_bot, SimpleGraph.reachable_bot] at hr
  simp at hr
