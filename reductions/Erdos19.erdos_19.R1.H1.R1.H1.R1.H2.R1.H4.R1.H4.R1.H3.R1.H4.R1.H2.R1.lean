import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

/-! Reduction splitting H4.R1.H3.R1.H4.R1.H2 (at least two degree-1 vertices) into 4 leaves by |T| and |H|:
1. H1: |T| = 15 or (|T| = 14 and |H| = 13)
2. H2: |T| = 14 and |H| <= 12
3. H3: |T| = 13
4. H4: 8 <= |T| <= 12 -/

open Finset
open scoped Classical

open private d Packing Packing.size Packing.linear
  Packing.full Packing.lower Packing.upper Packing.noFive
  Packing.paired complete pair_degree_eq
  Ready SaturatedRecovery from
  OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1

open E19NineStar

/-- Two degree-1 vertices with |T| = 15 or (|T| = 14 and |H| = 13). -/
def H1 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  (T.card = 15 ∨ (T.card = 14 ∧ (T.filter fun t => x ∉ t ∧ y ∉ t).card = 13)) →
  SaturatedRecovery T

/-- Two degree-1 vertices with |T| = 14 and |H| <= 12. -/
def H2 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  T.card = 14 → (T.filter fun t => x ∉ t ∧ y ∉ t).card ≤ 12 →
  SaturatedRecovery T

/-- Two degree-1 vertices with |T| = 13. -/
def H3 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  T.card = 13 → SaturatedRecovery T

/-- Two degree-1 vertices with 8 <= |T| <= 12. -/
def H4 : Prop := ∀ T, Packing T → ∀ x y, y ≠ x → d T x = 1 → d T y = 1 →
  8 ≤ T.card → T.card ≤ 12 → SaturatedRecovery T

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 T hT x hx _ ⟨y, hyx, hy⟩
  have hlo : 8 ≤ T.card := Packing.lower hT
  have hhi : T.card ≤ 15 := Packing.upper hT
  by_cases h15 : T.card = 15
  · exact h1 T hT x y hyx hx hy (Or.inl h15)
  · by_cases h14 : T.card = 14
    · by_cases hH13 : (T.filter fun t => x ∉ t ∧ y ∉ t).card = 13
      · exact h1 T hT x y hyx hx hy (Or.inr ⟨h14, hH13⟩)
      · have hH_le13 : (T.filter fun t => x ∉ t ∧ y ∉ t).card ≤ 13 := by
          obtain ⟨tx, htx⟩ := card_eq_one.mp hx
          have htx_in : tx ∈ T.filter fun t => x ∈ t := by rw [htx]; simp
          have hsub : T.filter (fun t => x ∉ t ∧ y ∉ t) ⊆ T.erase tx := fun t ht =>
            mem_erase.mpr ⟨fun heq => (mem_filter.mp ht).2.1 (heq ▸ (mem_filter.mp htx_in).2), (mem_filter.mp ht).1⟩
          have hc := card_le_card hsub
          rw [card_erase_of_mem (mem_filter.mp htx_in).1, h14] at hc; exact hc
        exact h2 T hT x y hyx hx hy h14 (by omega)
    · by_cases h13 : T.card = 13
      · exact h3 T hT x y hyx hx hy h13
      · exact h4 T hT x y hyx hx hy hlo (by omega)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1
