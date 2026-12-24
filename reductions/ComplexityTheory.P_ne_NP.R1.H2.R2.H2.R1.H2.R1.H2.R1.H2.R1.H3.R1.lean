import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @drdedge

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open ComplexityTheory

/- Count incidences by columns, then reduce packing to the minimum vertex cover
   problem at the capacity threshold for cubic hypergraphs. -/
def H1 : Prop :=
  let row := fun (t : ℕ × ℕ × ℕ) => ({t.1, t.2.1, t.2.2} : Finset ℕ)
  let cubic := fun (cs : List (ℕ × ℕ × ℕ)) =>
    (∀ t ∈ cs, (row t).card = 3 ∧ row t ⊆ Finset.range cs.length) ∧
    ∀ j < cs.length, (cs.filter fun t => decide (j ∈ row t)).length = 3
  ∀ cs, cubic cs → ∀ S : Finset ℕ, S ⊆ Finset.range cs.length →
    (cs.map fun t => (row t ∩ S).card).sum = 3 * S.card

def H2 : Prop :=
  let enc := fun (cs : List (ℕ × ℕ × ℕ)) =>
    let u := fun n => List.replicate n true ++ [false]
    cs.flatMap fun t => u t.1 ++ u t.2.1 ++ u t.2.2
  let row := fun (t : ℕ × ℕ × ℕ) => ({t.1, t.2.1, t.2.2} : Finset ℕ)
  let cubic := fun (cs : List (ℕ × ℕ × ℕ)) =>
    (∀ t ∈ cs, (row t).card = 3 ∧ row t ⊆ Finset.range cs.length) ∧
    ∀ j < cs.length, (cs.filter fun t => decide (j ∈ row t)).length = 3
  let cover := fun (cs : List (ℕ × ℕ × ℕ)) =>
    ∃ S : Finset ℕ, S ⊆ Finset.range cs.length ∧ 3 * S.card ≤ cs.length ∧
      ∀ t ∈ cs, 1 ≤ (row t ∩ S).card
  ¬ ∃ D : List Bool → Bool, IsPolyTime D ∧
    ∀ cs, cubic cs → (D (enc cs) = true ↔ cover cs)

private theorem saturate {α : Type} (f : α → ℕ) (l : List α)
    (cap : ∀ t ∈ l, f t ≤ 1) (h : l.length ≤ (l.map f).sum) :
    (l.map f).sum = l.length ∧ ∀ t ∈ l, 1 ≤ f t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, List.length_cons] at *
    obtain ⟨ha, hl⟩ := cap
    obtain ⟨he, ht⟩ := ih hl (by omega)
    exact ⟨by omega, by omega, ht⟩

private theorem tight {α : Type} (f : α → ℕ) (l : List α)
    (hit : ∀ t ∈ l, 1 ≤ f t) (h : (l.map f).sum ≤ l.length) :
    (l.map f).sum = l.length ∧ ∀ t ∈ l, f t ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons, List.map_cons, List.sum_cons, List.length_cons] at *
    obtain ⟨ha, hl⟩ := hit
    obtain ⟨he, ht⟩ := ih hl (by omega)
    exact ⟨by omega, by omega, ht⟩

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro count lower decider
  obtain ⟨D, hD, spec⟩ := decider
  apply lower
  refine ⟨D, hD, ?_⟩
  intro cs hc
  rw [spec cs hc]
  let row := fun (t : ℕ × ℕ × ℕ) => ({t.1, t.2.1, t.2.2} : Finset ℕ)
  constructor
  · rintro ⟨S, hs, bound, cap⟩
    have h := count cs hc S hs
    rw [← h] at bound
    obtain ⟨he, ones⟩ := saturate (fun t => (row t ∩ S).card) cs cap bound
    exact ⟨S, hs, (h.symm.trans he).le, ones⟩
  · rintro ⟨S, hs, bound, hit⟩
    have h := count cs hc S hs
    rw [← h] at bound
    obtain ⟨he, ones⟩ := tight (fun t => (row t ∩ S).card) cs hit bound
    exact ⟨S, hs, (h.symm.trans he).ge, ones⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
