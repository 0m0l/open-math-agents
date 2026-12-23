import OMAReductions.R_wpc_log_rank_conjecture_R1_H2_R1

-- Credit: @qwe75983
/-!
# A protocol using one bit per basis column

For @Dugongue's formulation, in the low-rank branch isolated by @zxcipo753.
Alice sends her entries on a spanning set of columns. After those queries,
every input still possible for Alice gives the same row, so Bob can send
the answer. The construction actually gives the bound rank + 1 at all ranks.
-/

open OMA.S_wpc_log_rank_conjecture

namespace BasisProtocol

variable {m n : ℕ} (f : Fin m → Fin n → Bool)

/-- On the rows still possible (P), the remaining columns T determine the output. -/
private theorem tree (T : Finset (Fin m → ℝ)) (P : Fin m → Prop)
    (cols : (T : Set (Fin m → ℝ)) ⊆ Set.range (commMatrix f).col)
    (det : ∀ x x', P x → P x' → (∀ v ∈ T, v x = v x') → f x = f x') :
    ∃ p : Protocol (Fin m) (Fin n), p.depth ≤ T.card + 1 ∧
      ∀ x, P x → ∀ y, p.eval x y = f x y := by
  classical
  induction T using Finset.induction_on generalizing P with
  | empty =>
    by_cases h : ∃ a, P a
    · obtain ⟨a, ha⟩ := h
      refine ⟨.bob (f a) (.leaf false) (.leaf true), by simp [Protocol.depth], ?_⟩
      intro x hx y
      rw [det x a hx ha (by simp)]
      cases hbit : f a y <;> simp [Protocol.eval, hbit]
    · exact ⟨.leaf false, by simp [Protocol.depth], fun x hx => (h ⟨x, hx⟩).elim⟩
  | @insert v T hv ih =>
    obtain ⟨j, rfl⟩ := cols (Finset.mem_insert_self v T)
    have step (b : Bool) := ih (fun x => P x ∧ f x j = b)
      (fun _ hw => cols (Finset.mem_insert_of_mem hw)) (by
        rintro x x' ⟨hx, h⟩ ⟨hx', h'⟩ agree
        apply det x x' hx hx'
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · change (if f x j then (1 : ℝ) else 0) = (if f x' j then 1 else 0)
          rw [h, h']
        · exact agree w hw)
    obtain ⟨p, hp, ep⟩ := step false
    obtain ⟨q, hq, eq⟩ := step true
    refine ⟨.alice (fun x => f x j) p q, ?_, ?_⟩
    · rw [Protocol.depth, Finset.card_insert_of_notMem hv]
      exact Nat.add_le_add_right (max_le hp hq) 1
    · intro x hx y
      cases h : f x j
      · simpa only [Protocol.eval, h, Bool.false_eq_true, if_false] using ep x ⟨hx, h⟩ y
      · simpa only [Protocol.eval, h, if_true] using eq x ⟨hx, h⟩ y

theorem bound : commComplexity f ≤ (commMatrix f).rank + 1 := by
  classical
  obtain ⟨T, cols, size, spans, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range (commMatrix f).col)
  have det (x x' : Fin m) (_ : True) (_ : True) (agree : ∀ v ∈ T, v x = v x') :
      f x = f x' := by
    funext j
    have hj : (commMatrix f).col j ∈ Submodule.span ℝ (T : Set (Fin m → ℝ)) := by
      rw [spans]
      exact Submodule.subset_span ⟨j, rfl⟩
    have he := Submodule.span_induction (p := fun v _ => v x = v x')
      (fun v hv => agree v hv) rfl
      (fun _ _ _ _ h g => congrArg₂ (· + ·) h g)
      (fun a _ _ h => congrArg (a • ·) h) hj
    change (if f x j then (1 : ℝ) else 0) = (if f x' j then 1 else 0) at he
    cases h : f x j <;> cases h' : f x' j <;> simp_all only [Bool.false_eq_true,
      if_true, if_false, zero_ne_one, one_ne_zero]
  obtain ⟨p, hp, ep⟩ := tree f T (fun _ => True) cols det
  rw [Matrix.rank_eq_finrank_span_cols, ← size]
  exact le_trans (Nat.sInf_le (s := {d | ∃ p : Protocol (Fin m) (Fin n),
    p.depth = d ∧ ∀ x y, p.eval x y = f x y}) ⟨p, rfl, fun x => ep x trivial⟩) hp

end BasisProtocol

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1_H2_R1.H1 := by
  -- On this range the constant polynomial 4 suffices.
  refine ⟨0, 4, by decide, ?_⟩
  intro m n f _ _ _ hr
  rw [pow_zero, mul_one]
  exact_mod_cast (BasisProtocol.bound f).trans (Nat.succ_le_succ hr)
