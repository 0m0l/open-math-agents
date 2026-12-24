import OMAReductions.R_opg_three_4_flows_conjecture_R1
import Mathlib

/-!
Reduction of `opg-three-4-flows-conjecture.R1.H2` (bridgeless loopless multigraphs admitting no
nowhere-zero `4`-flow) by proving unconditionally that `2 ≤ |V|`, `2 ≤ |E|`, and no vertex has
degree `1` (since an empty edge set has a trivial `4`-flow and a degree-`1` vertex would yield a
bridge), then splitting `|V| ≤ 10` (`H1`) from `11 ≤ |V|` (`H2`).
-/

namespace OMA.R_opg_three_4_flows_conjecture_R1_H2_R1

open OMA.S_opg_three_4_flows_conjecture

private lemma deg_ne_one_of_bridgeless {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends) (v : V) :
    (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≠ 1 := by
  intro hcard1
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard1
  have he_mem : e ∈ Finset.univ.filter (fun x : E => v ∈ ends x) := by
    rw [he_eq]; exact Finset.mem_singleton_self e
  have hve : v ∈ ends e := (Finset.mem_filter.mp he_mem).2
  have hnd := hloop e
  generalize hEq : ends e = p at hve hnd
  induction p using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hcases : v = a ∨ v = b := Sym2.mem_iff.mp hve
    have hstep_other : ∀ w : V, w ≠ v → ends e = s(v, w) → False := by
      intro w hwv hend
      have hpath := hbr e v w hend
      rcases Relation.ReflTransGen.cases_head hpath with hEq' | ⟨u, ⟨e', he'ne, he'end⟩, _⟩
      · exact hwv hEq'.symm
      · have hve' : v ∈ ends e' := by rw [he'end]; simp
        have hmem : e' ∈ Finset.univ.filter (fun x : E => v ∈ ends x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e', hve'⟩
        rw [he_eq, Finset.mem_singleton] at hmem
        exact he'ne hmem
    rcases hcases with rfl | rfl
    · exact hstep_other b hab.symm hEq
    · exact hstep_other a hab (hEq.trans Sym2.eq_swap)

private lemma card_bounds_of_no_nz4flow {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (hbr : Bridgeless ends)
    (hno4 : ¬ HasNZ4Flow ends Set.univ) :
    2 ≤ Fintype.card V ∧ 2 ≤ Fintype.card E := by
  have hEne : Nonempty E := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    apply hno4
    refine ⟨fun e => isEmptyElim e, fun e _ => isEmptyElim e, fun v => ?_⟩
    have : Finset.univ.filter (fun e : E => v ∈ ends e) = ∅ := Finset.eq_empty_of_isEmpty _
    rw [this]; simp
  obtain ⟨e₀⟩ := hEne
  have hnd := hloop e₀
  generalize hEq : ends e₀ = p at hnd
  induction p using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hV2 : 2 ≤ Fintype.card V := by
      have hle := Finset.card_le_univ ({a, b} : Finset V)
      rwa [Finset.card_pair hab] at hle
    have hdeg_pos : 1 ≤ (Finset.univ.filter (fun e : E => a ∈ ends e)).card := by
      refine Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, ?_⟩⟩
      rw [hEq]; simp
    have hdeg_ne1 := deg_ne_one_of_bridgeless ends hloop hbr a
    have hE2 : 2 ≤ Fintype.card E := by
      have hle := Finset.card_le_univ (Finset.univ.filter (fun e : E => a ∈ ends e))
      omega
    exact ⟨hV2, hE2⟩

/-- Small-order (`2 ≤ |V| ≤ 10`, `2 ≤ |E|`, no degree-`1` vertices) bridgeless loopless
multigraphs without a nowhere-zero `4`-flow satisfy the three `4`-flows conjecture. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    2 ≤ Fintype.card V → Fintype.card V ≤ 10 → 2 ≤ Fintype.card E →
    (∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≠ 1) →
    (∀ e, ¬ (ends e).IsDiag) → Bridgeless ends → ¬ HasNZ4Flow ends Set.univ →
      ∃ A : E → Fin 3, ∀ i : Fin 3, HasNZ4Flow ends {e | A e ≠ i}

/-- Higher-order (`11 ≤ |V|`, `2 ≤ |E|`, no degree-`1` vertices) bridgeless loopless multigraphs
without a nowhere-zero `4`-flow satisfy the three `4`-flows conjecture. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    11 ≤ Fintype.card V → 2 ≤ Fintype.card E →
    (∀ v : V, (Finset.univ.filter (fun e : E => v ∈ ends e)).card ≠ 1) →
    (∀ e, ¬ (ends e).IsDiag) → Bridgeless ends → ¬ HasNZ4Flow ends Set.univ →
      ∃ A : E → Fin 3, ∀ i : Fin 3, HasNZ4Flow ends {e | A e ≠ i}

theorem main : H1 → H2 → OMA.R_opg_three_4_flows_conjecture_R1.H2 := by
  intro h1 h2 V E _ _ _ ends hloop hbr hno4
  obtain ⟨hV2, hE2⟩ := card_bounds_of_no_nz4flow ends hloop hbr hno4
  have hne1 := deg_ne_one_of_bridgeless ends hloop hbr
  by_cases h10 : Fintype.card V ≤ 10
  · exact h1 V E ends hV2 h10 hE2 hne1 hloop hbr hno4
  · exact h2 V E ends (by omega) hE2 hne1 hloop hbr hno4

end OMA.R_opg_three_4_flows_conjecture_R1_H2_R1
