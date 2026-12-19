import OMAStatements.S_opg_strong_5_cycle_double_cover_conjecture
import Mathlib

/-!
# Strong 5-cycle double cover: the 4-flow case

Proved here: if the cubic multigraph `G` has a nowhere-zero 4-flow (equivalently, `G` is
3-edge-colourable), then every even edge set `C`, in particular every circuit, lies in one member
of a five cycle double cover. In the Klein group a nowhere-zero 4-flow is a pair of even edge
sets `A`, `B` with `A ∪ B = E`, and every edge lies in exactly two of `A`, `B`, `A + B`
(`+` is symmetric difference). Then

  `C`, `A + C`, `B + C`, `A + B + C`, `∅`

are even and form a cycle double cover. An edge outside `C` lies in exactly two of the last
three sets. An edge of `C` lies in `C` and in exactly one of the last three sets.

The open remainder concerns graphs without a nowhere-zero 4-flow (snarks). It is split by
whether `G / C`, the graph with `C` contracted to a vertex, has a nowhere-zero 4-flow. In
even-set language this asks for two even edge sets of `G` whose union contains every edge
outside `C`.
* `H1`: `G` has no nowhere-zero 4-flow, but `G / C` has one.
* `H2`: `G / C` has no nowhere-zero 4-flow.
-/

namespace OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3

open OMA.S_opg_strong_5_cycle_double_cover_conjecture

/-- `G` has no nowhere-zero 4-flow, but `G / C` has one: there are even sets `A`, `B` covering
every edge outside `C`, and no two even sets cover every edge. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    (∀ A B : Finset E, IsEven ends A → IsEven ends B → ∃ e, e ∉ A ∧ e ∉ B) →
    ∀ C : Finset E, IsCircuit ends C →
    (∃ A B : Finset E, IsEven ends A ∧ IsEven ends B ∧ ∀ e, e ∉ C → e ∈ A ∨ e ∈ B) →
      ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
        (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i

/-- `G / C` has no nowhere-zero 4-flow: no two even sets cover every edge outside `C`. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (∀ v, (Finset.univ.filter fun e => v ∈ ends e).card = 3) → Bridgeless ends →
    ∀ C : Finset E, IsCircuit ends C →
    (∀ A B : Finset E, IsEven ends A → IsEven ends B → ∃ e, e ∉ C ∧ e ∉ A ∧ e ∉ B) →
      ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
        (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i

section Basic

variable {V E : Type} [DecidableEq V] [DecidableEq E]

private lemma even_symmDiff (ends : E → Sym2 V) {X Y : Finset E}
    (hX : IsEven ends X) (hY : IsEven ends Y) : IsEven ends (symmDiff X Y) := by
  intro v
  have hf : (symmDiff X Y).filter (fun e => v ∈ ends e) =
      symmDiff (X.filter fun e => v ∈ ends e) (Y.filter fun e => v ∈ ends e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hf]
  set P := X.filter fun e => v ∈ ends e
  set Q := Y.filter fun e => v ∈ ends e
  have h1 : symmDiff P Q = (P ∪ Q) \ (P ∩ Q) := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have h2 : (symmDiff P Q).card = (P ∪ Q).card - (P ∩ Q).card := by
    rw [h1, Finset.card_sdiff_of_subset Finset.inter_subset_union]
  have h3 := Finset.card_union_add_card_inter P Q
  have h4 : (P ∩ Q).card ≤ (P ∪ Q).card := Finset.card_le_card Finset.inter_subset_union
  obtain ⟨a, ha⟩ := hX v
  obtain ⟨b, hb⟩ := hY v
  change P.card = a + a at ha
  change Q.card = b + b at hb
  refine ⟨a + b - (P ∩ Q).card, ?_⟩
  have h5 : (P ∩ Q).card ≤ a + b := by
    have := Finset.card_le_card (Finset.inter_subset_left : P ∩ Q ⊆ P)
    have := Finset.card_le_card (Finset.inter_subset_right : P ∩ Q ⊆ Q)
    omega
  rw [h2]
  omega

omit [DecidableEq E] in
private lemma even_empty (ends : E → Sym2 V) : IsEven ends (∅ : Finset E) := by
  intro v
  simp

/-- The membership pattern of an edge in the five sets, from its membership in `A`, `B`, `C`. -/
private def pat (a b c : Bool) : Fin 5 → Bool :=
  ![c, xor a c, xor b c, xor (xor a b) c, false]

private lemma pat_card : ∀ a b c : Bool, (a || b) = true →
    (Finset.univ.filter fun i => pat a b c i = true).card = 2 := by
  decide

/-- A nowhere-zero 4-flow, given as two even sets covering all edges, puts every even set `C`
into one member of a five cycle double cover. -/
theorem of_flow [Fintype E] (ends : E → Sym2 V) (A B : Finset E) (hA : IsEven ends A) (hB : IsEven ends B)
    (hAB : ∀ e, e ∈ A ∨ e ∈ B) (C : Finset E) (hC : IsEven ends C) :
    ∃ D : Fin 5 → Finset E, (∀ i, IsEven ends (D i)) ∧
      (∀ e, (Finset.univ.filter fun i => e ∈ D i).card = 2) ∧ ∃ i, C ⊆ D i := by
  let D : Fin 5 → Finset E :=
    ![C, symmDiff A C, symmDiff B C, symmDiff (symmDiff A B) C, ∅]
  refine ⟨D, ?_, ?_, ⟨0, fun e he => by simpa [D] using he⟩⟩
  · intro i
    fin_cases i
    · exact hC
    · exact even_symmDiff ends hA hC
    · exact even_symmDiff ends hB hC
    · exact even_symmDiff ends (even_symmDiff ends hA hB) hC
    · exact even_empty ends
  · intro e
    have hmem : ∀ i, e ∈ D i ↔ pat (decide (e ∈ A)) (decide (e ∈ B)) (decide (e ∈ C)) i = true := by
      intro i
      fin_cases i <;>
        by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> by_cases hc : e ∈ C <;>
          simp [D, pat, Finset.mem_symmDiff, ha, hb, hc]
    rw [Finset.filter_congr (fun i _ => hmem i)]
    apply pat_card
    rcases hAB e with h | h <;> simp [h]

end Basic

theorem main : H1 → H2 → type_of% @OMA.S_opg_strong_5_cycle_double_cover_conjecture.main := by
  intro h1 h2 V E _ _ _ _ ends hloop hcubic hbr C hC
  by_cases hG : ∃ A B : Finset E, IsEven ends A ∧ IsEven ends B ∧ ∀ e, e ∈ A ∨ e ∈ B
  · obtain ⟨A, B, hA, hB, hAB⟩ := hG
    exact of_flow ends A B hA hB hAB C hC.2.1
  · by_cases hGC : ∃ A B : Finset E, IsEven ends A ∧ IsEven ends B ∧
        ∀ e, e ∉ C → e ∈ A ∨ e ∈ B
    · refine h1 V E ends hloop hcubic hbr ?_ C hC hGC
      intro A B hA hB
      by_contra hno
      push Not at hno
      exact hG ⟨A, B, hA, hB, fun e => by
        by_contra h
        push Not at h
        exact h.2 (hno e h.1)⟩
    · refine h2 V E ends hloop hcubic hbr C hC ?_
      intro A B hA hB
      by_contra hno
      push Not at hno
      exact hGC ⟨A, B, hA, hB, fun e he => by
        by_contra h
        push Not at h
        exact h.2 (hno e he h.1)⟩

end OMA.R_opg_strong_5_cycle_double_cover_conjecture_R3
