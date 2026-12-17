import OMAStatements.S_mo_468146
import Mathlib

/-!
# Proof of mo-468146: Exact equivalence between set partitions and binary column vectors

Establishes the explicit equivalence between valid `g`-block partitions of `S` of total cost
`≤ D` and binary incidence vectors `x : Finset α → Bool` supported on `columns S` satisfying
exact coverage, cardinality, and budget constraints.
-/

namespace OMA.P_mo_468146

open OMA.S_mo_468146
open scoped BigOperators

private lemma mem_columns_iff {α : Type*} [DecidableEq α] (S T : Finset α) :
    T ∈ columns S ↔ T.Nonempty ∧ T ⊆ S := by
  dsimp [columns]
  rw [Finset.mem_erase, Finset.mem_powerset, Finset.nonempty_iff_ne_empty, and_comm]

theorem main_proof : ∀ {α : Type*} [DecidableEq α] (S : Finset α) (g : ℕ)
    (z u : Finset α → ℝ) (D : ℝ),
    ∃ e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x},
      ∀ P, (∀ T, (e P).val T = true ↔ T ∈ P.val) ∧
        (∑ T ∈ columns S, if (e P).val T = true then z T else 0) =
          (∑ T ∈ P.val, z T) ∧
        (∑ T ∈ columns S, if (e P).val T = true then u T else 0) =
          (∑ T ∈ P.val, u T) := by
  classical
  intro α _ S g z u D
  have hP_sub : ∀ {P : Finset (Finset α)}, PartitionOK S g z D P → P ⊆ columns S := by
    intro P hP T hT
    exact (mem_columns_iff S T).mpr (hP.1 T hT)
  have hsum_ite_P : ∀ {P : Finset (Finset α)} (_ : PartitionOK S g z D P) {β : Type}
      [AddCommMonoid β] (w : Finset α → β),
      (∑ T ∈ columns S, if decide (T ∈ P) = true then w T else 0) = ∑ T ∈ P, w T := by
    intro P hP β _ w
    have hsub := hP_sub hP
    calc (∑ T ∈ columns S, if decide (T ∈ P) = true then w T else 0)
        = ∑ T ∈ columns S, (if T ∈ P then w T else 0) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          simp
      _ = ∑ T ∈ columns S ∩ P, w T := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
      _ = ∑ T ∈ P, w T := by rw [Finset.inter_eq_right.mpr hsub]
  have htoFun : ∀ P : {P // PartitionOK S g z D P},
      BinaryOK S g z D (fun T => decide (T ∈ P.val)) := by
    rintro ⟨P, hP⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro T hT
      exact hP_sub hP (decide_eq_true_eq.mp hT)
    · intro a ha
      obtain ⟨T0, ⟨hT0P, haT0⟩, huniq⟩ := hP.2.1 a ha
      have hT0col : T0 ∈ columns S := hP_sub hP hT0P
      rw [Finset.sum_eq_single T0]
      · simp [hT0P, haT0]
      · intro T _ hne
        dsimp only
        have hnot : ¬ (decide (T ∈ P) = true ∧ a ∈ T) := by
          rintro ⟨h1, h2⟩
          exact hne (huniq T ⟨decide_eq_true_eq.mp h1, h2⟩)
        rw [if_neg hnot]
      · intro hnot
        exact False.elim (hnot hT0col)
    · have h1 := hsum_ite_P hP (fun _ => (1 : ℕ))
      simpa [Finset.sum_const, smul_eq_mul, hP.2.2.1] using h1
    · dsimp only
      rw [hsum_ite_P hP z]
      exact hP.2.2.2
  have hinvFun : ∀ x : {x // BinaryOK S g z D x},
      PartitionOK S g z D ((columns S).filter fun T => x.val T = true) := by
    rintro ⟨x, hx⟩
    let P := (columns S).filter fun T => x T = true
    have hmemP : ∀ T, T ∈ P ↔ x T = true := fun T => by
      simp only [P, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hx.1 T h, h⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro T hT
      have hcol : T ∈ columns S := (Finset.mem_filter.mp hT).1
      exact (mem_columns_iff S T).mp hcol
    · intro a ha
      have hcard : (P.filter fun T => a ∈ T).card = 1 := by
        have hsum := hx.2.1 a ha
        have heq : (∑ T ∈ columns S, if x T = true ∧ a ∈ T then (1 : ℕ) else 0) =
            (P.filter fun T => a ∈ T).card := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases h1 : x T = true <;> by_cases h2 : a ∈ T <;> simp [h1, h2]
        linarith
      obtain ⟨T0, hT0⟩ := Finset.card_eq_one.mp hcard
      refine ⟨T0, ?_, ?_⟩
      · have hmem : T0 ∈ P.filter fun T => a ∈ T := by rw [hT0]; exact Finset.mem_singleton_self T0
        exact Finset.mem_filter.mp hmem
      · intro T hT
        have hmem : T ∈ P.filter fun T => a ∈ T := Finset.mem_filter.mpr hT
        rw [hT0] at hmem
        exact Finset.mem_singleton.mp hmem
    · have hsum := hx.2.2.1
      have hcard : P.card = ∑ T ∈ columns S, if x T = true then (1 : ℕ) else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      linarith
    · have hsum := hx.2.2.2
      have heq : (∑ T ∈ P, z T) = ∑ T ∈ columns S, if x T = true then z T else 0 := by
        rw [Finset.sum_filter]
      linarith
  let e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x} :=
    { toFun := fun P => ⟨fun T => decide (T ∈ P.val), htoFun P⟩
      invFun := fun x => ⟨(columns S).filter fun T => x.val T = true, hinvFun x⟩
      left_inv := fun ⟨P, hP⟩ => by
        ext T
        simp only [Finset.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hP_sub hP h, h⟩⟩
      right_inv := fun ⟨x, hx⟩ => by
        ext T
        simp only [Finset.mem_filter, decide_eq_true_eq]
        by_cases hxt : x T = true
        · simp [hxt, hx.1 T hxt]
        · simp [hxt] }
  refine ⟨e, fun P => ⟨fun T => ?_, ?_, ?_⟩⟩
  · simp [e]
  · exact hsum_ite_P P.2 z
  · exact hsum_ite_P P.2 u

end OMA.P_mo_468146

theorem OMA.solution : type_of% @OMA.S_mo_468146.main := OMA.P_mo_468146.main_proof
