import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3

/- A high-degree vertex gives a short list of cuts. Only the low-degree
case below retains the parent's condition on maps to the five-cycle. -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) (x : Fin 25), G.CliqueFree 3 →
    12 ≤ G.degree x → (∀ v, G.degree v ≤ G.degree x) →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    (∀ v, G.degree v ≤ 11) →
    (∀ x : Fin 25, ¬ ∃ g : Fin 25 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    ∃ f : Fin 25 → Bool,
      (∑ u, ∑ v, if G.Adj u v ∧ f u = f v then 1 else 0) ≤ (50 : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3.H2 := by
  intro high low G triangleFree noFive
  obtain ⟨x, _, maximal⟩ := exists_max_image (univ : Finset (Fin 25)) (fun v => G.degree v)
    ⟨0, mem_univ 0⟩
  have atMost (v : Fin 25) := maximal v (mem_univ v)
  by_cases h : 12 ≤ G.degree x
  · exact high G x triangleFree h atMost
  · exact low G triangleFree (fun v => by have := atMost v; omega) noFive

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2
