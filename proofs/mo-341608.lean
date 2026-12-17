import OMAStatements.S_mo_341608
import Mathlib

/-!
# Infinite Hall criterion for vertex-disjoint ≤3-vertex paths

Proves `OMA.S_mo_341608.main`:
Given disjoint sets `A B : Set V`, an injection `sink : A ↪ B`, and finite choice sets
`choices : A → Finset (V ⊕ A)` satisfying Hall's condition `s.card ≤ (s.biUnion choices).card`
for all finite `s : Finset A`:
1. Infinite Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) yields
   an injective selection `f : A → V ⊕ A` with `f a ∈ choices a` for every `a : A`.
2. Setting `mid a = some m` when `f a = .inl m` and `none` when `f a = .inr _` gives valid routes,
   and disjointness of `routeVertices` for distinct `a ≠ b` follows from `Disjoint A B`,
   injectivity of `sink`, the validity constraint `m ∉ A ∧ m ∉ B`, and injectivity of `f`.
-/

open OMA.S_mo_341608

open OMA.S_mo_341608 in
theorem OMA.solution : type_of% @OMA.S_mo_341608.main := by
  intro V edge A B hAB sink choices hvalid hhall
  letI : DecidableEq (V ⊕ A) := Classical.decEq _
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hhall
  let mid : A → Option V := fun a =>
    match f a with
    | .inl m => some m
    | .inr _ => none
  refine ⟨mid, ?_, ?_⟩
  · intro a
    have hfa := hvalid a (f a) (hf_mem a)
    dsimp [mid]
    cases h : f a with
    | inl m =>
      rw [h] at hfa
      exact hfa
    | inr a' =>
      rw [h] at hfa
      exact hfa.2
  · intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    have ha_ne_b : (a : V) ≠ (b : V) := fun h => hab (Subtype.ext h)
    have hsa_ne_sb : (sink a : V) ≠ (sink b : V) := fun h =>
      hab (sink.injective (Subtype.ext h))
    have ha_ne_sb : (a : V) ≠ (sink b : V) := fun h =>
      Set.disjoint_left.mp hAB a.2 (h ▸ (sink b).2)
    have hb_ne_sa : (b : V) ≠ (sink a : V) := fun h =>
      Set.disjoint_left.mp hAB b.2 (h ▸ (sink a).2)
    have hroute_a := hvalid a (f a) (hf_mem a)
    have hroute_b := hvalid b (f b) (hf_mem b)
    rcases hva with (rfl | rfl) | hva_m
    · rcases hvb with (h1 | h1) | hvb_m
      · exact ha_ne_b h1
      · exact ha_ne_sb h1
      · dsimp [mid] at hvb_m
        cases hb : f b with
        | inl m' =>
          rw [hb] at hroute_b hvb_m
          simp only [Set.mem_setOf_eq, Option.some.injEq] at hvb_m
          exact hroute_b.1 (hvb_m ▸ a.2)
        | inr b' =>
          rw [hb] at hvb_m
          simp at hvb_m
    · rcases hvb with (h1 | h1) | hvb_m
      · exact hb_ne_sa h1.symm
      · exact hsa_ne_sb h1
      · dsimp [mid] at hvb_m
        cases hb : f b with
        | inl m' =>
          rw [hb] at hroute_b hvb_m
          simp only [Set.mem_setOf_eq, Option.some.injEq] at hvb_m
          exact hroute_b.2.1 (hvb_m ▸ (sink a).2)
        | inr b' =>
          rw [hb] at hvb_m
          simp at hvb_m
    · dsimp [mid] at hva_m
      cases ha : f a with
      | inr a' =>
        rw [ha] at hva_m
        simp at hva_m
      | inl m =>
        rw [ha] at hroute_a hva_m
        simp only [Set.mem_setOf_eq, Option.some.injEq] at hva_m
        rcases hvb with (h1 | h1) | hvb_m
        · exact hroute_a.1 (hva_m ▸ h1.symm ▸ b.2)
        · exact hroute_a.2.1 (hva_m ▸ h1.symm ▸ (sink b).2)
        · dsimp [mid] at hvb_m
          cases hb : f b with
          | inr b' =>
            rw [hb] at hvb_m
            simp at hvb_m
          | inl m' =>
            rw [hb] at hvb_m
            simp only [Set.mem_setOf_eq, Option.some.injEq] at hvb_m
            have hfab : f a = f b := by rw [ha, hb, hva_m, hvb_m]
            exact hab (hf_inj hfab)
