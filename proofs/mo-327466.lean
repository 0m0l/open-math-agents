import OMAStatements.S_mo_327466
import Mathlib

-- Credit: @pankajarm
universe u v

open OMA.S_mo_327466 in
theorem OMA.pt_closed_helper {A : Type u} (G : Set A) (R : (n : ℕ) → (Fin n → A) → A → Prop)
    (a : A) : Nonempty (ProofTree G R a) ↔
      ∀ C : Set A, G ⊆ C → (∀ n p b, R n p b → (∀ i, p i ∈ C) → b ∈ C) → a ∈ C := by
  constructor
  · rintro ⟨t⟩ C hG hR
    induction t with
    | ax h => exact hG h
    | step r _ ih => exact hR _ _ _ r ih
  · intro h
    apply h {b | Nonempty (ProofTree G R b)}
    · intro b hb
      exact ⟨ProofTree.ax hb⟩
    · intro n p b r hp
      exact ⟨ProofTree.step r (fun i => (hp i).some)⟩

open OMA.S_mo_327466 in
theorem OMA.def_expr_helper {A : Type u} (G : Set A) {Op : Type v} {arity : Op → ℕ}
    (act : (o : Op) → (Fin (arity o) → A) → A) (a : A) :
    (∃ e : DefExpr G Op arity, e.value act = a) ↔
      Nonempty (ProofTree G (OperationRule act) a) := by
  constructor
  · rintro ⟨e, rfl⟩
    induction e with
    | primitive x => exact ⟨ProofTree.ax x.2⟩
    | apply o e ih =>
      exact ⟨ProofTree.step (OperationRule.intro o _) (fun i => (ih i).some)⟩
  · rintro ⟨t⟩
    induction t with
    | ax h => exact ⟨DefExpr.primitive ⟨_, h⟩, rfl⟩
    | step r _ ih =>
      cases r with
      | intro o p =>
        choose e he using ih
        exact ⟨DefExpr.apply o e, by simp [DefExpr.value, he]⟩

theorem OMA.solution : type_of% @OMA.S_mo_327466.main :=
  ⟨fun G R a => OMA.pt_closed_helper G R a, fun G _ _ act a => OMA.def_expr_helper G act a⟩
