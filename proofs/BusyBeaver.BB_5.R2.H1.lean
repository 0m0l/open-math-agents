import OMAReductions.R_BusyBeaver_BB_5_R2

/-!
# `BusyBeaver.BB_5.R2.H1`: blank-writing 5-state machines halt within 6 steps

Own argument. A machine whose transitions only ever write the blank symbol never changes the
blank tape, so its configuration at each time is determined by its state alone. If it has not
halted after 6 steps, the states at times `0, …, 5` are six states of a 5-element type, so two
coincide; the run is then periodic and never halts, contradicting `M_isHalting`. Hence
`multiStep (init []) 6 = none`, i.e. `HaltsAfter (init []) 5`, and `haltingNumber ≤ 5`.

Reduction `reductions/BusyBeaver.BB_5.R2.lean` by @bigdegenenergy (PR #302191).
-/

namespace OMA.W48_BB5_R2_H1

open Turing Turing.BusyBeaver

/-- Writing a blank on the blank tape and moving leaves the blank tape. -/
theorem blank_move {Γ : Type} [Inhabited Γ] (d : Dir) :
    ((Tape.mk₁ ([] : List Γ)).write default).move d = Tape.mk₁ [] := by
  cases d
  · show Tape.mk _ _ _ = Tape.mk _ _ _
    congr 1
    exact ListBlank.cons_head_tail (ListBlank.mk ([] : List Γ)).tail
  · show Tape.mk _ _ _ = Tape.mk _ _ _
    congr 1
    exact ListBlank.cons_head_tail (ListBlank.mk ([] : List Γ))

/-- Iterating the bind-step from `none` stays at `none`. -/
theorem iter_none {α : Type} (g : α → Option α) (t : ℕ) :
    (fun x : Option α => x.bind g)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- A periodic orbit: if two times `i < j` give the same point, every time repeats an earlier one. -/
theorem periodic {α : Type} (F : α → α) (x : α) (i j : ℕ) (hij : i < j)
    (h : F^[i] x = F^[j] x) : ∀ n, ∃ m < j, F^[n] x = F^[m] x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < j
    · exact ⟨n, hn, rfl⟩
    · obtain ⟨t, rfl⟩ : ∃ t, n = t + j := ⟨n - j, by omega⟩
      obtain ⟨m, hm, e⟩ := ih (t + i) (by omega)
      refine ⟨m, hm, ?_⟩
      rw [Function.iterate_add_apply, ← h, ← Function.iterate_add_apply, e]

theorem main : OMA.R_BusyBeaver_BB_5_R2.H1 := by
  intro C hw
  classical
  let B : Tape C.Γ := Tape.mk₁ []
  let F : Option (Cfg C.Γ C.Λ) → Option (Cfg C.Γ C.Λ) := fun x => x.bind C.M.step
  let x0 : Option (Cfg C.Γ C.Λ) := some (Machine.init [])
  have hstep : ∀ q : Option C.Λ,
      C.M.step ⟨q, B⟩ = none ∨ ∃ q', C.M.step ⟨q, B⟩ = some ⟨q', B⟩ := by
    intro q
    rcases q with _ | q
    · left; rfl
    · rcases h : C.M q B.head with _ | ⟨p, s⟩
      · left
        simp only [Machine.step, h, Option.map_none]
      · right
        refine ⟨p, ?_⟩
        have hs := hw q B.head p s h
        cases s with
        | write sym d =>
          simp only at hs
          subst hs
          simp only [Machine.step, h, Option.map_some]
          rw [blank_move]
  have hseq : ∀ n, F^[n] x0 = none ∨ ∃ q, F^[n] x0 = some ⟨q, B⟩ := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨some default, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | ⟨q, h⟩
      · left; rw [h]; rfl
      · rw [h]
        exact hstep q
  have h6 : F^[6] x0 = none := by
    by_contra hne
    have hnn : ∀ k ≤ 6, F^[k] x0 ≠ none := by
      intro k hk hk0
      apply hne
      have e : 6 = (6 - k) + k := by omega
      rw [e, Function.iterate_add_apply, hk0]
      exact iter_none _ _
    have hr : ∀ k : Fin 6, ∃ r : C.Λ, F^[k] x0 = some ⟨some r, B⟩ := by
      intro k
      rcases hseq k with h | ⟨q, h⟩
      · exact absurd h (hnn k (by omega))
      · rcases q with _ | r
        · exfalso
          apply hnn (k + 1) (by omega)
          rw [Function.iterate_succ_apply', h]
          rfl
        · exact ⟨r, h⟩
    choose r hr using hr
    have hcard : Fintype.card C.Λ < Fintype.card (Fin 6) := by
      have := C.Λ_card
      simp only [Fintype.card_fin]
      omega
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt r hcard
    have heq : F^[a] x0 = F^[b] x0 := by rw [hr a, hr b, he]
    have hall : ∀ n, F^[n] x0 ≠ none := by
      intro n
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
      · obtain ⟨m, hm, e⟩ := periodic F x0 a b hlt heq n
        rw [e]
        exact hnn m (by omega)
      · obtain ⟨m, hm, e⟩ := periodic F x0 b a hlt heq.symm n
        rw [e]
        exact hnn m (by omega)
    obtain ⟨n, hn⟩ := (Machine.isHalting_iff_exists_haltsAt C.M).mp C.M_isHalting
    exact hall (n + 1) hn
  have hH : Machine.HaltsAfter C.M (Machine.init []) 5 := h6
  have hle : C.M.haltingNumber ≤ ((5 : ℕ) : ℕ∞) := sInf_le ⟨5, hH, rfl⟩
  exact_mod_cast hle

end OMA.W48_BB5_R2_H1

theorem OMA.solution : OMA.R_BusyBeaver_BB_5_R2.H1 := OMA.W48_BB5_R2_H1.main
