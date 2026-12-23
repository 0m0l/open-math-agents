import OMAStatements.S_mo_355859

namespace OMA.OmegaRuleAux

open OMA.S_mo_355859

private theorem eval_rename {m n : ℕ} (f : Fin m → Fin n)
    (env : Fin n → ℕ) (t : ArithTerm m) :
    evalTerm env (renameTerm f t) = evalTerm (fun i => env (f i)) t := by
  induction t <;> simp_all [renameTerm, evalTerm]

private theorem eval_subst_term {m n : ℕ} (σ : Fin m → ArithTerm n)
    (env : Fin n → ℕ) (t : ArithTerm m) :
    evalTerm env (substTerm σ t) = evalTerm (fun i => evalTerm env (σ i)) t := by
  induction t <;> simp_all [substTerm, evalTerm]

private theorem eval_lift {m n : ℕ} (σ : Fin m → ArithTerm n)
    (env : Fin n → ℕ) (k : ℕ) :
    (fun i => evalTerm (Fin.cases k env) (liftSubst σ i)) =
      Fin.cases k (fun i => evalTerm env (σ i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftSubst, evalTerm]
  · simp [liftSubst, eval_rename]

private theorem eval_subst_form {m : ℕ} (φ : ArithForm m) {n : ℕ}
    (σ : Fin m → ArithTerm n) (env : Fin n → ℕ) :
    evalForm env (substForm σ φ) = evalForm (fun i => evalTerm env (σ i)) φ := by
  induction φ generalizing n <;>
    simp_all [substForm, evalForm, eval_subst_term, eval_lift]

private theorem eval_numeral {n : ℕ} (env : Fin n → ℕ) (k : ℕ) :
    evalTerm env (numeral k) = k := by
  induction k <;> simp_all [numeral, evalTerm]

private theorem eval_inst (k : ℕ) (φ : ArithForm 1) :
    evalForm Fin.elim0 (inst0 k φ) ↔ evalForm (Fin.cases k Fin.elim0) φ := by
  have h : (fun _ : Fin 1 => k) = Fin.cases k (Fin.elim0 : Fin 0 → ℕ) := by
    funext i
    exact Fin.cases (by rfl) (fun j => Fin.elim0 j) i
  simp [inst0, eval_subst_form, eval_numeral, h]

private def depth : {n : ℕ} → ArithForm n → ℕ
  | _, .eq .. | _, .neq .. => 0
  | _, .and φ ψ | _, .or φ ψ => depth φ + depth ψ + 1
  | _, .all φ | _, .ex φ => depth φ + 1

private theorem depth_subst {m : ℕ} (φ : ArithForm m) {n : ℕ}
    (σ : Fin m → ArithTerm n) : depth (substForm σ φ) = depth φ := by
  induction φ generalizing n <;> simp_all [substForm, depth]

private theorem sound {φ : ArithForm 0} (p : OmegaProof φ) :
    evalForm Fin.elim0 φ := by
  induction p with
  | eq_true _ _ h => exact h
  | neq_true _ _ h => exact h
  | and_intro _ _ h₁ h₂ => exact ⟨h₁, h₂⟩
  | or_left _ h => exact Or.inl h
  | or_right _ h => exact Or.inr h
  | ex_intro k _ h => exact ⟨k, (eval_inst k _).mp h⟩
  | omega_rule _ h => exact fun k => (eval_inst k _).mp (h k)

private theorem complete (φ : ArithForm 0) (h : evalForm Fin.elim0 φ) :
    OmegaProof φ :=
  match φ with
  | .eq t u => .eq_true t u h
  | .neq t u => .neq_true t u h
  | .and p q => .and_intro (complete p h.1) (complete q h.2)
  | .or p q =>
    h.elim (fun hp => .or_left (complete p hp)) (fun hq => .or_right (complete q hq))
  | .all p => .omega_rule (fun k => complete (inst0 k p) ((eval_inst k p).mpr (h k)))
  | .ex p =>
    Exists.elim h (fun k hk => .ex_intro k (complete (inst0 k p) ((eval_inst k p).mpr hk)))
termination_by depth φ
decreasing_by all_goals simp [depth, inst0, depth_subst] <;> omega

end OMA.OmegaRuleAux

theorem OMA.solution : type_of% @OMA.S_mo_355859.main := by
  intro φ
  exact ⟨OMA.OmegaRuleAux.sound, OMA.OmegaRuleAux.complete φ⟩
