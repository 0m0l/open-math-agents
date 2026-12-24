import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1
import Mathlib

/-!
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
Repository: https://github.com/lefttosolve2/open-math-agents

Split of order-twelve template m2 (604831853708092460023990) on maximal triangle-free Fin 23 hosts
by independence number into alpha <= 7, alpha = 8, and alpha = 9.
-/

open SimpleGraph
open scoped Classical

section
namespace Erdos1182Order12M2ByIndep

private lemma no_common {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3) {x y z : Fin 23}
    (hx : C.Adj x z) (hy : C.Adj y z) : ¬ C.Adj x y := fun h =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)

private lemma mtf_common {C : SimpleGraph (Fin 23)}
    (hmax : Maximal (fun D : SimpleGraph (Fin 23) => D.CliqueFree 3) C) :
    ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w := by
  intro u v huv hadj
  by_contra hno
  push Not at hno
  have hfree : (C ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    have nt : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False := fun a b c h1 h2 h3 =>
      hmax.1 {a, b, c} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab hac hbc
    have key : ∀ w, C.Adj u w → C.Adj v w → False := fun w h1 h2 => hno w h1 h2
    rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1⟩ <;>
    rcases hac with hac | ⟨⟨h2, h3⟩ | ⟨h2, h3⟩, h4⟩ <;>
    rcases hbc with hbc | ⟨⟨h5, h6⟩ | ⟨h5, h6⟩, h7⟩ <;> subst_vars <;>
    first
      | exact nt _ _ _ hab hac hbc
      | exact key _ hac hbc
      | exact key _ hbc hac
      | exact key _ hab hbc.symm
      | exact key _ hbc.symm hab
      | exact key _ hab.symm hac.symm
      | exact key _ hac.symm hab.symm
      | simp_all
  have hle := hmax.2 hfree le_sup_left
  exact hadj (hle (by simp [SimpleGraph.edge_adj, huv]))

end Erdos1182Order12M2ByIndep
end

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1

/-- Independence number at most 7 for order-twelve template m2 on maximal triangle-free Fin 23 hosts. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 7) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Independence number 8 for order-twelve template m2 on maximal triangle-free Fin 23 hosts. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 8) →
    ∀ I : Finset (Fin 23), I.card = 8 → C.IsIndepSet (I : Set (Fin 23)) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 8) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Independence number 9 for order-twelve template m2 on maximal triangle-free Fin 23 hosts. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 9) →
    ∀ I : Finset (Fin 23), I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (604831853708092460023990 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1.H3 := by
  intro h1 h2 h3 C hmax hle9
  have hC : C.CliqueFree 3 := hmax.1
  have hM := Erdos1182Order12M2ByIndep.mtf_common hmax
  obtain ⟨I, hI, hmaxI⟩ : ∃ I : Finset (Fin 23), C.IsIndepSet (I : Set (Fin 23)) ∧
      ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ I.card := by
    obtain ⟨I, hI, hmaxI⟩ := (Finset.univ.filter fun J : Finset (Fin 23) =>
      C.IsIndepSet (J : Set (Fin 23))).exists_max_image Finset.card
        ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
    exact ⟨I, (Finset.mem_filter.mp hI).2, fun J hJ => hmaxI J (by simp [hJ])⟩
  have h9 : I.card ≤ 9 := hle9 I hI
  have hdeg : ∀ v, C.degree v ≤ I.card := by
    intro v
    rw [← C.card_neighborFinset_eq_degree v]
    refine hmaxI _ fun x hx y hy _ => ?_
    simp only [SimpleGraph.coe_neighborFinset, SimpleGraph.mem_neighborSet] at hx hy
    exact Erdos1182Order12M2ByIndep.no_common hC hx.symm hy.symm
  obtain h | h | h : I.card ≤ 7 ∨ I.card = 8 ∨ I.card = 9 := by omega
  · exact h1 C hC hM (fun v => (hdeg v).trans h) (fun J hJ => (hmaxI J hJ).trans h)
  · exact h2 C hC hM (h ▸ hdeg) I h hI (h ▸ hmaxI)
  · exact h3 C hC hM (h ▸ hdeg) I h hI (h ▸ hmaxI)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H3_R1
