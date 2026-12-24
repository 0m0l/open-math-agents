import OMAStatements.S_mo_221660
import Mathlib.Data.Finite.Prod

-- Credit: @pankajarm

open OMA.S_mo_221660

namespace OMA.P_mo_221660

variable {A : Type*} [Ring A]

lemma mul_support {M N : ℕ → ℕ → A} {i j : ℕ}
    (h : coneMul M N i j ≠ 0) : ∃ k, M i k ≠ 0 ∧ N k j ≠ 0 := by
  classical
  by_contra hn
  have hz : ∀ k, M i k * N k j = 0 := by
    intro k
    by_cases hm : M i k = 0
    · simp [hm]
    · have hN : N k j = 0 := by
        by_contra hN
        exact hn ⟨k, hm, hN⟩
      simp [hN]
  exact h (by simp [coneMul, hz])

lemma closed {M N : ℕ → ℕ → A} (hM : IsConeMatrix M) (hN : IsConeMatrix N) :
    IsConeMatrix (coneMul M N) := by
  constructor
  · intro i
    have hf : (⋃ k ∈ {k | M i k ≠ 0}, {j | N k j ≠ 0}).Finite :=
      (hM.1 i).biUnion fun k _ => hN.1 k
    refine hf.subset ?_
    intro j hj
    obtain ⟨k, hm, hn⟩ := mul_support hj
    exact Set.mem_iUnion₂_of_mem hm hn
  · intro j
    have hf : (⋃ k ∈ {k | N k j ≠ 0}, {i | M i k ≠ 0}).Finite :=
      (hN.2 j).biUnion fun k _ => hM.2 k
    refine hf.subset ?_
    intro i hi
    obtain ⟨k, hm, hn⟩ := mul_support hi
    exact Set.mem_iUnion₂_of_mem hn hm

lemma absorbed {M N : ℕ → ℕ → A} (hM : IsConeMatrix M) (hN : IsFinSupp N) :
    IsFinSupp (coneMul M N) ∧ IsFinSupp (coneMul N M) := by
  let s : Set (ℕ × ℕ) := {p | N p.1 p.2 ≠ 0}
  change s.Finite at hN
  have hr := hN.image Prod.fst
  have hc := hN.image Prod.snd
  have hl : (⋃ k ∈ Prod.fst '' s, {i | M i k ≠ 0}).Finite :=
    hr.biUnion fun k _ => hM.2 k
  have hh : (⋃ k ∈ Prod.snd '' s, {j | M k j ≠ 0}).Finite :=
    hc.biUnion fun k _ => hM.1 k
  constructor
  · refine (hl.prod hc).subset ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨k, hm, hn⟩ := mul_support hij
    exact ⟨Set.mem_iUnion₂_of_mem ⟨(k, j), hn, rfl⟩ hm, ⟨(k, j), hn, rfl⟩⟩
  · refine (hr.prod hh).subset ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨k, hn, hm⟩ := mul_support hij
    exact ⟨⟨(i, k), hn, rfl⟩, Set.mem_iUnion₂_of_mem ⟨(i, k), hn, rfl⟩ hm⟩

lemma shift_cone : IsConeMatrix (shift A) := by
  constructor
  · intro i
    refine (Set.finite_singleton (i + 1)).subset ?_
    intro j hj
    by_contra h
    exact hj (if_neg h)
  · intro j
    refine (Set.finite_singleton (j - 1)).subset ?_
    intro i hi
    change i = j - 1
    by_contra h
    exact hi (if_neg (by omega))

lemma shiftT_cone : IsConeMatrix (shiftT A) :=
  ⟨(shift_cone (A := A)).2, (shift_cone (A := A)).1⟩

lemma shift_mul : coneMul (shift A) (shiftT A) = coneOne A := by
  funext i j
  unfold coneMul
  rw [finsum_eq_single _ (i + 1)]
  · simp [shift, shiftT, coneOne]
  · intro k hk
    simp [shift, hk]

lemma shiftT_mul_zero (j : ℕ) : coneMul (shiftT A) (shift A) 0 j = 0 := by
  simp [coneMul, shiftT]

lemma shiftT_mul_succ (i j : ℕ) :
    coneMul (shiftT A) (shift A) (i + 1) j = coneOne A (i + 1) j := by
  unfold coneMul
  rw [finsum_eq_single _ i]
  · simp [shiftT, shift, coneOne, eq_comm]
  · intro k hk
    simp [shiftT, Ne.symm hk]

end OMA.P_mo_221660

open OMA.P_mo_221660

theorem OMA.solution : type_of% @OMA.S_mo_221660.main := by
  intro A _
  refine ⟨fun _ _ => closed, fun _ _ => absorbed, shift_cone, shiftT_cone, shift_mul, ?_, ?_⟩
  · refine (Set.finite_singleton ((0, 0) : ℕ × ℕ)).subset ?_
    rintro ⟨i, j⟩ h
    change coneOne A i j - coneMul (shiftT A) (shift A) i j ≠ 0 at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (h (by simp [shiftT_mul_zero, coneOne])).elim
    | succ i => exact (h (by rw [shiftT_mul_succ, sub_self])).elim
  · intro hA h
    letI := hA
    rw [shift_mul] at h
    have he := congrFun (congrFun h 0) 0
    exact (one_ne_zero : (1 : A) ≠ 0) (by simpa [coneOne, shiftT_mul_zero] using he)
