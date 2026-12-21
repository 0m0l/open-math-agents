import OMAStatements.S_mo_215062
import Mathlib

open Finset OMA.S_mo_215062

theorem OMA.solution : type_of% @OMA.S_mo_215062.main := by
  intro T S N k
  classical
  let X := Fin k → Finset (Fin T ⊕ Fin S)
  let D (s : Finset (Fin T)) : Finset X := Fintype.piFinset fun _ => ((s.map Function.Embedding.inl)ᶜ).powersetCard N
  let M (x : X) := univ.filter fun j : Fin T => ∀ t, Sum.inl j ∉ x t
  have hm (x : X) (s : Finset (Fin T)) : x ∈ D s ↔ (∀ t, (x t).card = N) ∧ s ⊆ M x := by
    dsimp only [X] at *
    simp only [D, Fintype.mem_piFinset, mem_powersetCard, subset_iff, mem_compl, mem_map, Function.Embedding.inl_apply, M, mem_filter, mem_univ, true_and]
    constructor
    · intro a
      exact ⟨fun t => (a t).2, fun j hj t ht => (a t).1 ht ⟨j,hj,rfl⟩⟩
    · rintro ⟨a,b⟩ t
      refine ⟨?_, a t⟩
      intro z hz
      rintro ⟨j,hj,rfl⟩
      exact b hj t hz
  have he (x : X) : M x = ∅ ↔ ∀ j, ∃ t, Sum.inl j ∈ x t := by simp [M, eq_empty_iff_forall_notMem]
  have hrow (x : X) : (if Good T S N k x then (1:ℤ) else 0) = ∑ s : Finset (Fin T), if x ∈ D s then (-1:ℤ)^s.card else 0 := by
    simp only [hm, Good, ← he]
    by_cases h : ∀ t, (x t).card = N
    · simp only [h, implies_true, true_and, ← sum_filter]
      have e : univ.filter (fun s => s ⊆ M x) = (M x).powerset := by ext; simp
      rw [e, sum_powerset_neg_one_pow_card]
    · simp [h]
  have hc (s : Finset (Fin T)) : (D s).card = ((T-s.card+S).choose N)^k := by
    have h := s.card_le_univ
    have hh : s.card ≤ T := by simpa using h
    dsimp only [X] at *
    simp [D, Fintype.card_piFinset, card_compl, show T+S-s.card = T-s.card+S by omega]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  push_cast
  change (∑ x : X, (if Good T S N k x then (1:ℤ) else 0)) = _
  simp_rw [hrow]
  rw [sum_comm]
  have hc' (s : Finset (Fin T)) : (∑ x : X, if x ∈ D s then (-1:ℤ)^s.card else 0) = (-1:ℤ)^s.card * (((T-s.card+S).choose N : ℤ)^k) := by
    rw [← sum_filter]
    simp [hc, mul_comm]
  simp_rw [hc']
  simpa [nsmul_eq_mul, mul_left_comm, mul_assoc] using (sum_powerset_apply_card (x := (univ : Finset (Fin T))) (fun i => (-1:ℤ)^i * ((T-i+S).choose N : ℤ)^k))
