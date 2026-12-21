import OMAStatements.S_mo_264201

open OMA.S_mo_264201

/-! ### Section 1: Substitution Semantics and `TI(ω²)` -/

private def envInsert {n : Nat} (d : Fin (n + 1)) (k : Nat) (env : Fin n → Nat) :
    Fin (n + 1) → Nat := fun ⟨i, hi⟩ =>
  if hlt : i < d.val then
    env ⟨i, by omega⟩
  else if _ : i = d.val then
    k
  else
    env ⟨i - 1, by omega⟩

private theorem evalTerm_numeral {n : Nat} (env : Fin n → Nat) :
    ∀ k : Nat, evalTerm env (numeral k) = k
  | 0 => rfl
  | k + 1 => by
    dsimp only [numeral, evalTerm]
    rw [evalTerm_numeral env k]

private theorem evalTerm_substAtTerm {n : Nat} (d : Fin (n + 1)) (k : Nat) (env : Fin n → Nat) :
    ∀ t : ArithTerm (n + 1), evalTerm env (substAtTerm d k t) = evalTerm (envInsert d k env) t
  | .var ⟨i, hi⟩ => by
    dsimp only [substAtTerm, evalTerm, envInsert]
    by_cases hlt : i < d.val
    · rw [dif_pos hlt, dif_pos hlt]; rfl
    · rw [dif_neg hlt, dif_neg hlt]
      by_cases heq : i = d.val
      · rw [dif_pos heq, dif_pos heq]
        exact evalTerm_numeral env k
      · rw [dif_neg heq, dif_neg heq]; rfl
  | .zero => rfl
  | .succ t => by
    dsimp only [substAtTerm, evalTerm]
    rw [evalTerm_substAtTerm d k env t]
  | .add t1 t2 => by
    dsimp only [substAtTerm, evalTerm]
    rw [evalTerm_substAtTerm d k env t1, evalTerm_substAtTerm d k env t2]
  | .mul t1 t2 => by
    dsimp only [substAtTerm, evalTerm]
    rw [evalTerm_substAtTerm d k env t1, evalTerm_substAtTerm d k env t2]

private theorem envInsert_succ_cons {n : Nat} (d : Fin (n + 1)) (k a : Nat) (env : Fin n → Nat) :
    envInsert d.succ k (envCons a env) = envCons a (envInsert d k env) := by
  funext ⟨i, hi⟩
  cases i with
  | zero =>
    dsimp only [envInsert, envCons, Fin.succ]
    have h0 : 0 < d.val + 1 := Nat.zero_lt_succ d.val
    rw [dif_pos h0]
  | succ m =>
    dsimp only [envInsert, envCons, Fin.succ]
    by_cases hlt : m < d.val
    · have hlt' : m + 1 < d.val + 1 := Nat.succ_lt_succ hlt
      rw [dif_pos hlt', dif_pos hlt]
    · have hlt' : ¬ (m + 1 < d.val + 1) := fun h => hlt (Nat.lt_of_succ_lt_succ h)
      rw [dif_neg hlt', dif_neg hlt]
      by_cases heq : m = d.val
      · have heq' : m + 1 = d.val + 1 := congrArg Nat.succ heq
        rw [dif_pos heq', dif_pos heq]
      · have heq' : m + 1 ≠ d.val + 1 := fun h => heq (Nat.succ.inj h)
        rw [dif_neg heq', dif_neg heq]
        have hm : m ≠ 0 := by omega
        cases m with
        | zero => exact absurd rfl hm
        | succ r => rfl

private theorem envInsert_zero {n : Nat} (k : Nat) (env : Fin n → Nat) :
    envInsert ⟨0, Nat.zero_lt_succ n⟩ k env = envCons k env := by
  funext ⟨i, hi⟩
  cases i with
  | zero =>
    dsimp only [envInsert, envCons]
    rfl
  | succ m =>
    dsimp only [envInsert, envCons]
    have h1 : ¬ (m + 1 < 0) := Nat.not_lt_zero _
    have h2 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [dif_neg h1, dif_neg h2]
    rfl

private theorem holds_substAtForm {n : Nat} (d : Fin (n + 1)) (k : Nat) :
    ∀ (env : Fin n → Nat) (φ : ArithForm (n + 1)),
      Holds env (substAtForm d k φ) ↔ Holds (envInsert d k env) φ
  | env, .eq t1 t2 => by
    simp only [substAtForm, Holds, evalTerm_substAtTerm]
  | env, .neq t1 t2 => by
    simp only [substAtForm, Holds, evalTerm_substAtTerm]
  | env, .lt t1 t2 => by
    simp only [substAtForm, Holds, evalTerm_substAtTerm]
  | env, .ge t1 t2 => by
    simp only [substAtForm, Holds, evalTerm_substAtTerm]
  | env, .and φ ψ => by
    simp only [substAtForm, Holds]
    rw [holds_substAtForm d k env φ, holds_substAtForm d k env ψ]
  | env, .or φ ψ => by
    simp only [substAtForm, Holds]
    rw [holds_substAtForm d k env φ, holds_substAtForm d k env ψ]
  | env, .all φ => by
    simp only [substAtForm, Holds]
    constructor
    · intro h a
      have ha := (holds_substAtForm d.succ k (envCons a env) φ).mp (h a)
      rw [envInsert_succ_cons] at ha
      exact ha
    · intro h a
      apply (holds_substAtForm d.succ k (envCons a env) φ).mpr
      rw [envInsert_succ_cons]
      exact h a
  | env, .ex φ => by
    simp only [substAtForm, Holds]
    constructor
    · rintro ⟨a, ha⟩
      have ha' := (holds_substAtForm d.succ k (envCons a env) φ).mp ha
      rw [envInsert_succ_cons] at ha'
      exact ⟨a, ha'⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, (holds_substAtForm d.succ k (envCons a env) φ).mpr ?_⟩
      rw [envInsert_succ_cons]
      exact ha

private theorem holds_subst0Form {n : Nat} (env : Fin n → Nat) (φ : ArithForm (n + 1)) (k : Nat) :
    Holds env (subst0Form φ k) ↔ Holds (envCons k env) φ := by
  unfold subst0Form
  rw [holds_substAtForm, envInsert_zero]

private theorem qDepth_substAtForm {n : Nat} (d : Fin (n + 1)) (k : Nat) :
    ∀ φ : ArithForm (n + 1), qDepth (substAtForm d k φ) = qDepth φ
  | .eq _ _ => by simp only [substAtForm, qDepth]
  | .neq _ _ => by simp only [substAtForm, qDepth]
  | .lt _ _ => by simp only [substAtForm, qDepth]
  | .ge _ _ => by simp only [substAtForm, qDepth]
  | .and φ ψ => by
    simp only [substAtForm, qDepth]
    rw [qDepth_substAtForm d k φ, qDepth_substAtForm d k ψ]
  | .or φ ψ => by
    simp only [substAtForm, qDepth]
    rw [qDepth_substAtForm d k φ, qDepth_substAtForm d k ψ]
  | .all φ => by
    simp only [substAtForm, qDepth]
    rw [qDepth_substAtForm d.succ k φ]
  | .ex φ => by
    simp only [substAtForm, qDepth]
    rw [qDepth_substAtForm d.succ k φ]

private theorem holds_negForm :
    ∀ {n : Nat} (env : Fin n → Nat) (φ : ArithForm n),
      Holds env (negForm φ) ↔ ¬ Holds env φ
  | _, _, .eq _ _ => Iff.rfl
  | _, _, .neq _ _ => by
    dsimp only [negForm, Holds]
    exact Classical.not_not.symm
  | _, _, .lt _ _ => by
    dsimp only [negForm, Holds]
    exact Nat.not_lt.symm
  | _, _, .ge _ _ => by
    dsimp only [negForm, Holds]
    exact Nat.not_le.symm
  | _, env, .and φ ψ => by
    dsimp only [negForm, Holds]
    rw [holds_negForm env φ, holds_negForm env ψ]
    exact not_and_or.symm
  | _, env, .or φ ψ => by
    dsimp only [negForm, Holds]
    rw [holds_negForm env φ, holds_negForm env ψ]
    exact not_or.symm
  | _, env, .all φ => by
    dsimp only [negForm, Holds]
    constructor
    · rintro ⟨a, ha⟩ hall
      exact (holds_negForm (envCons a env) φ).mp ha (hall a)
    · intro h
      have hex := Classical.not_forall.mp h
      rcases hex with ⟨a, ha⟩
      exact ⟨a, (holds_negForm (envCons a env) φ).mpr ha⟩
  | _, env, .ex φ => by
    dsimp only [negForm, Holds]
    constructor
    · intro h ⟨a, ha⟩
      exact (holds_negForm (envCons a env) φ).mp (h a) ha
    · intro h a
      exact (holds_negForm (envCons a env) φ).mpr (fun ha => h ⟨a, ha⟩)

/-! ### Section 2: Part 1 — `TI(ω²)`, Soundness, and Consistency -/

private theorem ordLt_acc : ∀ α : OrdLtW2, Acc OrdLt α := by
  rintro ⟨a, b⟩
  induction a using Nat.strongRecOn generalizing b with
  | ind a iha =>
    induction b using Nat.strongRecOn with
    | ind b ihb =>
      refine Acc.intro (a, b) (fun ⟨a', b'⟩ hlt => ?_)
      rcases hlt with ha | ⟨rfl, hb⟩
      · exact iha a' ha b'
      · exact ihb b' hb

private theorem isRecOmegaProof_to_omegaProv {α : OrdLtW2} {p : Nat} {φ : ArithForm 0}
    (h : IsRecOmegaProof α p φ) : OmegaProv α φ := by
  induction h with
  | eqTrue h => exact OmegaProv.eqTrue h
  | neqTrue h => exact OmegaProv.neqTrue h
  | ltTrue h => exact OmegaProv.ltTrue h
  | geTrue h => exact OmegaProv.geTrue h
  | andIntro h1 h2 _ _ ih1 ih2 => exact OmegaProv.andIntro h1 h2 ih1 ih2
  | orLeft h1 _ ih => exact OmegaProv.orLeft h1 ih
  | orRight h1 _ ih => exact OmegaProv.orRight h1 ih
  | exIntro k h1 _ ih => exact OmegaProv.exIntro k h1 ih
  | omegaRule _ _ hs _ hlt _ ih => exact OmegaProv.omegaRule hs hlt ih

private theorem omegaProv_sound {α : OrdLtW2} {φ : ArithForm 0}
    (h : OmegaProv α φ) : TrueArith φ := by
  induction h with
  | eqTrue h => exact h
  | neqTrue h => exact h
  | ltTrue h => exact h
  | geTrue h => exact h
  | andIntro _ _ _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | orLeft _ _ ih => exact Or.inl ih
  | orRight _ _ ih => exact Or.inr ih
  | exIntro k _ _ ih =>
    exact ⟨k, (holds_subst0Form Fin.elim0 _ k).mp ih⟩
  | omegaRule _ _ _ ih =>
    intro n
    exact (holds_subst0Form Fin.elim0 _ n).mp (ih n)

private theorem isRecOmegaProof_consistent {α β : OrdLtW2} {p q : Nat} {φ : ArithForm 0}
    (h1 : IsRecOmegaProof α p φ) (h2 : IsRecOmegaProof β q (negForm φ)) : False := by
  have ht1 : TrueArith φ := omegaProv_sound (isRecOmegaProof_to_omegaProv h1)
  have ht2 : TrueArith (negForm φ) := omegaProv_sound (isRecOmegaProof_to_omegaProv h2)
  exact (holds_negForm Fin.elim0 φ).mp ht2 ht1

/-! ### Section 3: Part 2 — Height-`< ω²` Completeness and `FinProv` Separation -/

private def formSize : ∀ {n : Nat}, ArithForm n → Nat
  | _, .eq _ _ => 0
  | _, .neq _ _ => 0
  | _, .lt _ _ => 0
  | _, .ge _ _ => 0
  | _, .and φ ψ => formSize φ + formSize ψ + 1
  | _, .or φ ψ => formSize φ + formSize ψ + 1
  | _, .all φ => formSize φ + 1
  | _, .ex φ => formSize φ + 1

private theorem formSize_substAtForm {n : Nat} (d : Fin (n + 1)) (k : Nat) :
    ∀ φ : ArithForm (n + 1), formSize (substAtForm d k φ) = formSize φ
  | .eq _ _ => by simp only [substAtForm, formSize]
  | .neq _ _ => by simp only [substAtForm, formSize]
  | .lt _ _ => by simp only [substAtForm, formSize]
  | .ge _ _ => by simp only [substAtForm, formSize]
  | .and φ ψ => by
    simp only [substAtForm, formSize]
    rw [formSize_substAtForm d k φ, formSize_substAtForm d k ψ]
  | .or φ ψ => by
    simp only [substAtForm, formSize]
    rw [formSize_substAtForm d k φ, formSize_substAtForm d k ψ]
  | .all φ => by
    simp only [substAtForm, formSize]
    rw [formSize_substAtForm d.succ k φ]
  | .ex φ => by
    simp only [substAtForm, formSize]
    rw [formSize_substAtForm d.succ k φ]

private theorem omegaProv_complete_aux :
    ∀ (sz : Nat) (φ : ArithForm 0), formSize φ ≤ sz → TrueArith φ →
      ∃ b : Nat, OmegaProv (qDepth φ, b) φ
  | sz, .eq t1 t2, _, h => ⟨0, OmegaProv.eqTrue h⟩
  | sz, .neq t1 t2, _, h => ⟨0, OmegaProv.neqTrue h⟩
  | sz, .lt t1 t2, _, h => ⟨0, OmegaProv.ltTrue h⟩
  | sz, .ge t1 t2, _, h => ⟨0, OmegaProv.geTrue h⟩
  | 0, .and _ _, hsz, _ => absurd hsz (by dsimp only [formSize]; omega)
  | sz + 1, .and φ ψ, hsz, ⟨h1, h2⟩ => by
    have hsz1 : formSize φ ≤ sz := by dsimp only [formSize] at hsz; omega
    have hsz2 : formSize ψ ≤ sz := by dsimp only [formSize] at hsz; omega
    rcases omegaProv_complete_aux sz φ hsz1 h1 with ⟨b1, hp1⟩
    rcases omegaProv_complete_aux sz ψ hsz2 h2 with ⟨b2, hp2⟩
    refine ⟨Nat.max b1 b2 + 1, OmegaProv.andIntro ?_ ?_ hp1 hp2⟩
    · dsimp only [qDepth, OrdLt]
      by_cases hlt : qDepth φ < Nat.max (qDepth φ) (qDepth ψ)
      · exact Or.inl hlt
      · exact Or.inr ⟨by unfold Nat.max at hlt ⊢; omega,
          by unfold Nat.max; omega⟩
    · dsimp only [qDepth, OrdLt]
      by_cases hlt : qDepth ψ < Nat.max (qDepth φ) (qDepth ψ)
      · exact Or.inl hlt
      · exact Or.inr ⟨by unfold Nat.max at hlt ⊢; omega,
          by unfold Nat.max; omega⟩
  | 0, .or _ _, hsz, _ => absurd hsz (by dsimp only [formSize]; omega)
  | sz + 1, .or φ ψ, hsz, h => by
    have hsz1 : formSize φ ≤ sz := by dsimp only [formSize] at hsz; omega
    have hsz2 : formSize ψ ≤ sz := by dsimp only [formSize] at hsz; omega
    rcases h with h1 | h2
    · rcases omegaProv_complete_aux sz φ hsz1 h1 with ⟨b1, hp1⟩
      refine ⟨b1 + 1, OmegaProv.orLeft ?_ hp1⟩
      dsimp only [qDepth, OrdLt]
      by_cases hlt : qDepth φ < Nat.max (qDepth φ) (qDepth ψ)
      · exact Or.inl hlt
      · exact Or.inr ⟨by unfold Nat.max at hlt ⊢; omega, Nat.lt_succ_self b1⟩
    · rcases omegaProv_complete_aux sz ψ hsz2 h2 with ⟨b2, hp2⟩
      refine ⟨b2 + 1, OmegaProv.orRight ?_ hp2⟩
      dsimp only [qDepth, OrdLt]
      by_cases hlt : qDepth ψ < Nat.max (qDepth φ) (qDepth ψ)
      · exact Or.inl hlt
      · exact Or.inr ⟨by unfold Nat.max at hlt ⊢; omega, Nat.lt_succ_self b2⟩
  | 0, .ex _, hsz, _ => absurd hsz (by dsimp only [formSize]; omega)
  | sz + 1, .ex φ, hsz, ⟨k, hk⟩ => by
    have hsz' : formSize (subst0Form φ k) ≤ sz := by
      unfold subst0Form
      rw [formSize_substAtForm]
      dsimp only [formSize] at hsz
      omega
    have ht' : TrueArith (subst0Form φ k) := (holds_subst0Form Fin.elim0 φ k).mpr hk
    rcases omegaProv_complete_aux sz (subst0Form φ k) hsz' ht' with ⟨b, hp⟩
    refine ⟨0, OmegaProv.exIntro k ?_ hp⟩
    dsimp only [qDepth, OrdLt]
    unfold subst0Form
    rw [qDepth_substAtForm]
    exact Or.inl (Nat.lt_succ_self (qDepth φ))
  | 0, .all _, hsz, _ => absurd hsz (by dsimp only [formSize]; omega)
  | sz + 1, .all φ, hsz, hall => by
    have hstep : ∀ n : Nat, ∃ b : Nat, OmegaProv (qDepth (subst0Form φ n), b) (subst0Form φ n) := by
      intro n
      have hsz' : formSize (subst0Form φ n) ≤ sz := by
        unfold subst0Form
        rw [formSize_substAtForm]
        dsimp only [formSize] at hsz
        omega
      exact omegaProv_complete_aux sz (subst0Form φ n) hsz'
        ((holds_subst0Form Fin.elim0 φ n).mpr (hall n))
    let bfn : Nat → Nat := fun n => Classical.choose (hstep n)
    refine ⟨0, OmegaProv.omegaRule (fun n => (qDepth (subst0Form φ n), bfn n)) ?_ ?_⟩
    · intro n
      dsimp only [qDepth, OrdLt]
      unfold subst0Form
      rw [qDepth_substAtForm]
      exact Or.inl (Nat.lt_succ_self (qDepth φ))
    · intro n
      exact Classical.choose_spec (hstep n)

private theorem omegaProv_complete (φ : ArithForm 0) (h : TrueArith φ) :
    ∃ b : Nat, OmegaProv (qDepth φ, b) φ :=
  omegaProv_complete_aux (formSize φ) φ (Nat.le_refl _) h

private theorem sep_omegaRule_from_finProv :
    ∃ φ : ArithForm 0, TrueArith φ ∧ HasRecOmegaProofLtW2 φ ∧ ¬ FinProv φ := by
  let φ : ArithForm 0 := .all (.eq (.var ⟨0, Nat.zero_lt_one⟩) (.var ⟨0, Nat.zero_lt_one⟩))
  refine ⟨φ, fun _ => rfl, ?_, fun h => by dsimp only [φ] at h; cases h⟩
  have hcode : ∃ c : Nat.Partrec.Code, ∀ n : Nat, Nat.pair 0 0 ∈ c.eval n := by
    rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (Computable.const (α := Nat) (Nat.pair 0 0)).partrec) with ⟨c, hc⟩
    exact ⟨c, fun n => by rw [hc]; exact Part.mem_some _⟩
  rcases hcode with ⟨c, hc⟩
  refine ⟨(1, 0), Nat.pair 8 (Encodable.encode c),
    IsRecOmegaProof.omegaRule c (fun _ => Nat.pair 0 0) (fun _ => (0, 0)) hc
      (fun _ => Or.inl Nat.zero_lt_one) ?_⟩
  intro n
  simp only [subst0Form, substAtForm]
  exact IsRecOmegaProof.eqTrue rfl

/-! ### Section 4: Part 3 — Effective Recursive `PA_ω` Completeness (`Δ⁰₀`, `Π⁰₁`, `Π⁰₂`) -/

private def evalQF {n : Nat} (env : Fin n → Nat) : ArithForm n → Bool
  | .eq t1 t2 => decide (evalTerm env t1 = evalTerm env t2)
  | .neq t1 t2 => decide (evalTerm env t1 ≠ evalTerm env t2)
  | .lt t1 t2 => decide (evalTerm env t1 < evalTerm env t2)
  | .ge t1 t2 => decide (evalTerm env t1 ≥ evalTerm env t2)
  | .and φ ψ => evalQF env φ && evalQF env ψ
  | .or φ ψ => evalQF env φ || evalQF env ψ
  | .all _ => false
  | .ex _ => false

private def qfProofCode {n : Nat} (env : Fin n → Nat) : ArithForm n → Nat
  | .eq _ _ => Nat.pair 0 0
  | .neq _ _ => Nat.pair 1 0
  | .lt _ _ => Nat.pair 2 0
  | .ge _ _ => Nat.pair 3 0
  | .and φ ψ => Nat.pair 4 (Nat.pair (qfProofCode env φ) (qfProofCode env ψ))
  | .or φ ψ => if evalQF env φ then Nat.pair 5 (qfProofCode env φ) else Nat.pair 6 (qfProofCode env ψ)
  | .all _ => 0
  | .ex _ => 0

private def qfHeight : ∀ {n : Nat}, ArithForm n → Nat
  | _, .eq _ _ => 0
  | _, .neq _ _ => 0
  | _, .lt _ _ => 0
  | _, .ge _ _ => 0
  | _, .and φ ψ => Nat.max (qfHeight φ) (qfHeight ψ) + 1
  | _, .or φ ψ => Nat.max (qfHeight φ) (qfHeight ψ) + 1
  | _, .all _ => 0
  | _, .ex _ => 0

private theorem evalQF_eq_true_iff {n : Nat} (env : Fin n → Nat) :
    ∀ φ : ArithForm n, qDepth φ = 0 → (evalQF env φ = true ↔ Holds env φ)
  | .eq t1 t2, _ => by dsimp only [evalQF, Holds]; exact decide_eq_true_iff
  | .neq t1 t2, _ => by dsimp only [evalQF, Holds]; exact decide_eq_true_iff
  | .lt t1 t2, _ => by dsimp only [evalQF, Holds]; exact decide_eq_true_iff
  | .ge t1 t2, _ => by dsimp only [evalQF, Holds]; exact decide_eq_true_iff
  | .and φ ψ, hq => by
    dsimp only [qDepth] at hq
    have hq1 : qDepth φ = 0 := by unfold Nat.max at hq; omega
    have hq2 : qDepth ψ = 0 := by unfold Nat.max at hq; omega
    dsimp only [evalQF, Holds]
    rw [Bool.and_eq_true, evalQF_eq_true_iff env φ hq1, evalQF_eq_true_iff env ψ hq2]
  | .or φ ψ, hq => by
    dsimp only [qDepth] at hq
    have hq1 : qDepth φ = 0 := by unfold Nat.max at hq; omega
    have hq2 : qDepth ψ = 0 := by unfold Nat.max at hq; omega
    dsimp only [evalQF, Holds]
    rw [Bool.or_eq_true, evalQF_eq_true_iff env φ hq1, evalQF_eq_true_iff env ψ hq2]
  | .all _, hq => absurd hq (by dsimp only [qDepth]; omega)
  | .ex _, hq => absurd hq (by dsimp only [qDepth]; omega)

private theorem evalQF_substAtForm {n : Nat} (d : Fin (n + 1)) (k : Nat) (env : Fin n → Nat) :
    ∀ φ : ArithForm (n + 1),
      evalQF env (substAtForm d k φ) = evalQF (envInsert d k env) φ
  | .eq t1 t2 => by simp only [substAtForm, evalQF, evalTerm_substAtTerm]
  | .neq t1 t2 => by simp only [substAtForm, evalQF, evalTerm_substAtTerm]
  | .lt t1 t2 => by simp only [substAtForm, evalQF, evalTerm_substAtTerm]
  | .ge t1 t2 => by simp only [substAtForm, evalQF, evalTerm_substAtTerm]
  | .and φ ψ => by
    simp only [substAtForm, evalQF]
    rw [evalQF_substAtForm d k env φ, evalQF_substAtForm d k env ψ]
  | .or φ ψ => by
    simp only [substAtForm, evalQF]
    rw [evalQF_substAtForm d k env φ, evalQF_substAtForm d k env ψ]
  | .all _ => by simp only [substAtForm, evalQF]
  | .ex _ => by simp only [substAtForm, evalQF]

private theorem qfProofCode_substAtForm {n : Nat} (d : Fin (n + 1)) (k : Nat) (env : Fin n → Nat) :
    ∀ φ : ArithForm (n + 1),
      qfProofCode env (substAtForm d k φ) = qfProofCode (envInsert d k env) φ
  | .eq _ _ => by simp only [substAtForm, qfProofCode]
  | .neq _ _ => by simp only [substAtForm, qfProofCode]
  | .lt _ _ => by simp only [substAtForm, qfProofCode]
  | .ge _ _ => by simp only [substAtForm, qfProofCode]
  | .and φ ψ => by
    simp only [substAtForm, qfProofCode]
    rw [qfProofCode_substAtForm d k env φ, qfProofCode_substAtForm d k env ψ]
  | .or φ ψ => by
    simp only [substAtForm, qfProofCode]
    rw [evalQF_substAtForm d k env φ, qfProofCode_substAtForm d k env φ, qfProofCode_substAtForm d k env ψ]
  | .all _ => by simp only [substAtForm, qfProofCode]
  | .ex _ => by simp only [substAtForm, qfProofCode]

private theorem qfHeight_substAtForm {n : Nat} (d : Fin (n + 1)) (k : Nat) :
    ∀ φ : ArithForm (n + 1), qfHeight (substAtForm d k φ) = qfHeight φ
  | .eq _ _ => by simp only [substAtForm, qfHeight]
  | .neq _ _ => by simp only [substAtForm, qfHeight]
  | .lt _ _ => by simp only [substAtForm, qfHeight]
  | .ge _ _ => by simp only [substAtForm, qfHeight]
  | .and φ ψ => by
    simp only [substAtForm, qfHeight]
    rw [qfHeight_substAtForm d k φ, qfHeight_substAtForm d k ψ]
  | .or φ ψ => by
    simp only [substAtForm, qfHeight]
    rw [qfHeight_substAtForm d k φ, qfHeight_substAtForm d k ψ]
  | .all _ => by simp only [substAtForm, qfHeight]
  | .ex _ => by simp only [substAtForm, qfHeight]

private theorem isRecOmegaProof_qf :
    ∀ (φ : ArithForm 0), qDepth φ = 0 → TrueArith φ →
      IsRecOmegaProof (0, qfHeight φ) (qfProofCode Fin.elim0 φ) φ
  | .eq _ _, _, h => IsRecOmegaProof.eqTrue h
  | .neq _ _, _, h => IsRecOmegaProof.neqTrue h
  | .lt _ _, _, h => IsRecOmegaProof.ltTrue h
  | .ge _ _, _, h => IsRecOmegaProof.geTrue h
  | .and φ ψ, hq, ⟨h1, h2⟩ => by
    dsimp only [qDepth] at hq
    have hq1 : qDepth φ = 0 := by unfold Nat.max at hq; omega
    have hq2 : qDepth ψ = 0 := by unfold Nat.max at hq; omega
    exact IsRecOmegaProof.andIntro (β1 := (0, qfHeight φ)) (β2 := (0, qfHeight ψ))
      (Or.inr ⟨rfl, by dsimp only [qfHeight]; unfold Nat.max; omega⟩)
      (Or.inr ⟨rfl, by dsimp only [qfHeight]; unfold Nat.max; omega⟩)
      (isRecOmegaProof_qf φ hq1 h1)
      (isRecOmegaProof_qf ψ hq2 h2)
  | .or φ ψ, hq, h => by
    dsimp only [qDepth] at hq
    have hq1 : qDepth φ = 0 := by unfold Nat.max at hq; omega
    have hq2 : qDepth ψ = 0 := by unfold Nat.max at hq; omega
    dsimp only [qfProofCode]
    cases hb : evalQF Fin.elim0 φ with
    | true =>
      have h1 : TrueArith φ := (evalQF_eq_true_iff Fin.elim0 φ hq1).mp hb
      rw [if_pos rfl]
      exact IsRecOmegaProof.orLeft (β := (0, qfHeight φ))
        (Or.inr ⟨rfl, by dsimp only [qfHeight]; unfold Nat.max; omega⟩)
        (isRecOmegaProof_qf φ hq1 h1)
    | false =>
      have h2 : TrueArith ψ := by
        rcases h with h1 | h2
        · have ht := (evalQF_eq_true_iff Fin.elim0 φ hq1).mpr h1
          rw [hb] at ht
          exact False.elim (Bool.false_ne_true ht)
        · exact h2
      rw [if_neg (by decide)]
      exact IsRecOmegaProof.orRight (β := (0, qfHeight ψ))
        (Or.inr ⟨rfl, by dsimp only [qfHeight]; unfold Nat.max; omega⟩)
        (isRecOmegaProof_qf ψ hq2 h2)
  | .all _, hq, _ => absurd hq (by dsimp only [qDepth]; omega)
  | .ex _, hq, _ => absurd hq (by dsimp only [qDepth]; omega)

private theorem primrec_evalTerm_general {α : Type} [Primcodable α] {n : Nat}
    (env : α → Fin n → Nat) (henv : ∀ i : Fin n, Primrec (fun a => env a i)) :
    ∀ t : ArithTerm n, Primrec (fun a => evalTerm (env a) t)
  | .var i => henv i
  | .zero => Primrec.const 0
  | .succ t => Primrec.succ.comp (primrec_evalTerm_general env henv t)
  | .add t1 t2 =>
    Primrec.nat_add.comp (primrec_evalTerm_general env henv t1)
      (primrec_evalTerm_general env henv t2)
  | .mul t1 t2 =>
    Primrec.nat_mul.comp (primrec_evalTerm_general env henv t1)
      (primrec_evalTerm_general env henv t2)

private theorem primrec_evalQF_general {α : Type} [Primcodable α] {n : Nat}
    (env : α → Fin n → Nat) (henv : ∀ i : Fin n, Primrec (fun a => env a i)) :
    ∀ φ : ArithForm n, Primrec (fun a => evalQF (env a) φ)
  | .eq t1 t2 => by
    have hp := Primrec.eq.comp (primrec_evalTerm_general env henv t1)
      (primrec_evalTerm_general env henv t2)
    refine (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq (fun a => ?_)
    dsimp only [evalQF]
    by_cases h : evalTerm (env a) t1 = evalTerm (env a) t2 <;> simp [h]
  | .neq t1 t2 => by
    have hp := Primrec.eq.comp (primrec_evalTerm_general env henv t1)
      (primrec_evalTerm_general env henv t2)
    refine (Primrec.ite hp (Primrec.const false) (Primrec.const true)).of_eq (fun a => ?_)
    dsimp only [evalQF]
    by_cases h : evalTerm (env a) t1 = evalTerm (env a) t2 <;> simp [h]
  | .lt t1 t2 => by
    have hp := Primrec.nat_lt.comp (primrec_evalTerm_general env henv t1)
      (primrec_evalTerm_general env henv t2)
    refine (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq (fun a => ?_)
    dsimp only [evalQF]
    by_cases h : evalTerm (env a) t1 < evalTerm (env a) t2 <;> simp [h]
  | .ge t1 t2 => by
    have hp := Primrec.nat_le.comp (primrec_evalTerm_general env henv t2)
      (primrec_evalTerm_general env henv t1)
    refine (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq (fun a => ?_)
    dsimp only [evalQF]
    by_cases h : evalTerm (env a) t2 ≤ evalTerm (env a) t1 <;> simp [h]
  | .and φ ψ =>
    Primrec.and.comp (primrec_evalQF_general env henv φ)
      (primrec_evalQF_general env henv ψ)
  | .or φ ψ =>
    Primrec.or.comp (primrec_evalQF_general env henv φ)
      (primrec_evalQF_general env henv ψ)
  | .all _ => Primrec.const false
  | .ex _ => Primrec.const false

private theorem primrec_qfProofCode_general {α : Type} [Primcodable α] {n : Nat}
    (env : α → Fin n → Nat) (henv : ∀ i : Fin n, Primrec (fun a => env a i)) :
    ∀ φ : ArithForm n, Primrec (fun a => qfProofCode (env a) φ)
  | .eq _ _ => Primrec.const (Nat.pair 0 0)
  | .neq _ _ => Primrec.const (Nat.pair 1 0)
  | .lt _ _ => Primrec.const (Nat.pair 2 0)
  | .ge _ _ => Primrec.const (Nat.pair 3 0)
  | .and φ ψ => by
    dsimp only [qfProofCode]
    exact Primrec₂.comp Primrec₂.natPair (Primrec.const 4)
      (Primrec₂.comp Primrec₂.natPair (primrec_qfProofCode_general env henv φ)
        (primrec_qfProofCode_general env henv ψ))
  | .or φ ψ => by
    dsimp only [qfProofCode]
    exact Primrec.ite (Primrec.eq.comp (primrec_evalQF_general env henv φ) (Primrec.const true))
      (Primrec₂.comp Primrec₂.natPair (Primrec.const 5) (primrec_qfProofCode_general env henv φ))
      (Primrec₂.comp Primrec₂.natPair (Primrec.const 6) (primrec_qfProofCode_general env henv ψ))
  | .all _ => Primrec.const 0
  | .ex _ => Primrec.const 0

private theorem recOmega_complete_pi01 (φ : ArithForm 1) (hq : qDepth φ = 0)
    (h : TrueArith (.all φ)) : ∃ p : Nat, IsRecOmegaProof (1, 0) p (.all φ) := by
  let f : Nat → Nat := fun n => qfProofCode (fun _ => n) φ
  have hf : Primrec f :=
    primrec_qfProofCode_general (fun n _ => n) (fun _ => Primrec.id) φ
  rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.to_comp.partrec) with ⟨c, hc⟩
  refine ⟨Nat.pair 8 (Encodable.encode c),
    IsRecOmegaProof.omegaRule c f (fun _ => (0, qfHeight φ))
      (fun n => by rw [hc]; exact Part.mem_some _)
      (fun _ => Or.inl Nat.zero_lt_one) ?_⟩
  intro n
  have hsub_q : qDepth (subst0Form φ n) = 0 := by
    unfold subst0Form
    rw [qDepth_substAtForm]
    exact hq
  have hsub_t : TrueArith (subst0Form φ n) := (holds_subst0Form Fin.elim0 φ n).mpr (h n)
  have hproof := isRecOmegaProof_qf (subst0Form φ n) hsub_q hsub_t
  have hEqH : qfHeight (subst0Form φ n) = qfHeight φ := by
    unfold subst0Form
    exact qfHeight_substAtForm _ n φ
  have hEqC : qfProofCode Fin.elim0 (subst0Form φ n) = f n := by
    unfold subst0Form f
    rw [qfProofCode_substAtForm, envInsert_zero]
    have henv : envCons n Fin.elim0 = (fun _ : Fin 1 => n) := by
      funext ⟨i, hi⟩
      cases i with
      | zero => rfl
      | succ _ => omega
    rw [henv]
  rw [hEqH, hEqC] at hproof
  exact hproof

private theorem recOmega_complete_pi02 (φ : ArithForm 2) (hq : qDepth φ = 0)
    (h : TrueArith (.all (.ex φ))) : ∃ p : Nat, IsRecOmegaProof (2, 0) p (.all (.ex φ)) := by
  let env2 : Nat × Nat → Fin 2 → Nat := fun p => envCons p.2 (fun _ => p.1)
  have henv2 : ∀ i : Fin 2, Primrec (fun p : Nat × Nat => env2 p i) := by
    intro ⟨i, hi⟩
    cases i with
    | zero => exact Primrec.snd
    | succ m =>
      cases m with
      | zero => exact Primrec.fst
      | succ _ => omega
  have hEvalPrim : Primrec (fun p : Nat × Nat => evalQF (env2 p) φ) :=
    primrec_evalQF_general env2 henv2 φ
  have hCodePrim : Primrec (fun p : Nat × Nat => qfProofCode (env2 p) φ) :=
    primrec_qfProofCode_general env2 henv2 φ
  let search : Nat →. Nat := fun n => Nat.rfind (fun k => Part.some (evalQF (env2 (n, k)) φ))
  have hSearchPartrec : Partrec search :=
    Partrec.rfind (hEvalPrim.to_comp.partrec)
  have hSearchDom : ∀ n : Nat, (search n).Dom := by
    intro n
    rcases h n with ⟨k, hk⟩
    have hcons : envCons n Fin.elim0 = (fun _ : Fin 1 => n) := by
      funext ⟨i, hi⟩
      cases i with
      | zero => rfl
      | succ _ => omega
    rw [hcons] at hk
    have htrue : evalQF (env2 (n, k)) φ = true := (evalQF_eq_true_iff (env2 (n, k)) φ hq).mpr hk
    rcases Nat.rfind_min' (p := fun k => evalQF (env2 (n, k)) φ) htrue with ⟨m, hm, _⟩
    exact Part.dom_iff_mem.mpr ⟨m, hm⟩
  let witness : Nat → Nat := fun n => (search n).get (hSearchDom n)
  have hWitnessComp : Computable witness := by
    change Partrec (fun n => (witness n : Part Nat))
    have hEq : (fun n => (witness n : Part Nat)) = search := by
      funext n
      exact Part.some_get (hSearchDom n)
    rw [hEq]
    exact hSearchPartrec
  let f : Nat → Nat := fun n =>
    Nat.pair 7 (Nat.pair (witness n) (qfProofCode (env2 (n, witness n)) φ))
  have hfComp : Computable f :=
    (Primrec.to_comp Primrec₂.natPair).comp
      ((Computable.const 7).pair
        ((Primrec.to_comp Primrec₂.natPair).comp
          (hWitnessComp.pair (hCodePrim.to_comp.comp (Computable.id.pair hWitnessComp)))))
  rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hfComp.partrec) with ⟨c, hc⟩
  refine ⟨Nat.pair 8 (Encodable.encode c),
    IsRecOmegaProof.omegaRule c f (fun _ => (1, 0))
      (fun n => by rw [hc]; exact Part.mem_some _)
      (fun _ => Or.inl (by decide)) ?_⟩
  intro n
  have hmem : witness n ∈ search n := Part.get_mem (hSearchDom n)
  have htrue : evalQF (env2 (n, witness n)) φ = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec hmem)).symm
  have hholds : Holds (env2 (n, witness n)) φ :=
    (evalQF_eq_true_iff (env2 (n, witness n)) φ hq).mp htrue
  -- Connect `subst0Form (.ex φ) n = .ex (substAtForm ⟨1, _⟩ n φ)`
  simp only [subst0Form, substAtForm]
  refine IsRecOmegaProof.exIntro (α := (1, 0)) (β := (0, qfHeight φ)) (witness n) (Or.inl Nat.zero_lt_one) ?_
  have hsub_q : qDepth (subst0Form (substAtForm ⟨1, by decide⟩ n φ) (witness n)) = 0 := by
    unfold subst0Form
    rw [qDepth_substAtForm, qDepth_substAtForm]
    exact hq
  have henv_eq : envInsert ⟨1, by decide⟩ n (envInsert ⟨0, Nat.zero_lt_succ 0⟩ (witness n) Fin.elim0) =
      env2 (n, witness n) := by
    funext ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ _ => omega
  have hsub_t : TrueArith (subst0Form (substAtForm ⟨1, by decide⟩ n φ) (witness n)) := by
    unfold TrueArith subst0Form
    rw [holds_substAtForm, holds_substAtForm, henv_eq]
    exact hholds
  have hproof := isRecOmegaProof_qf
    (subst0Form (substAtForm ⟨1, by decide⟩ n φ) (witness n)) hsub_q hsub_t
  have hEqH : qfHeight (subst0Form (substAtForm ⟨1, by decide⟩ n φ) (witness n)) = qfHeight φ := by
    unfold subst0Form
    rw [qfHeight_substAtForm, qfHeight_substAtForm]
  have hEqC : qfProofCode Fin.elim0 (subst0Form (substAtForm ⟨1, by decide⟩ n φ) (witness n)) =
      qfProofCode (env2 (n, witness n)) φ := by
    unfold subst0Form
    rw [qfProofCode_substAtForm, qfProofCode_substAtForm, henv_eq]
  rw [hEqH, hEqC] at hproof
  exact hproof

/-! ### Section 5: Parts 4 & 5 — Halting-Complement Equivalence and the r.e. Barrier -/

private theorem hasRecOmegaProofNotHalts_iff (c : Nat.Partrec.Code) :
    HasRecOmegaProofNotHalts c ↔ ¬ (c.eval 0).Dom := by
  constructor
  · rintro ⟨e, he⟩ hdom
    rcases Part.dom_iff_mem.mp hdom with ⟨x, hx⟩
    rcases Nat.Partrec.Code.evaln_complete.mp hx with ⟨k, hk⟩
    rcases he k with ⟨_, _, _, hnone⟩
    have hsome : Nat.Partrec.Code.evaln k c 0 = some x := hk
    rw [hsome] at hnone
    exact Bool.false_ne_true hnone
  · intro hndom
    rcases Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp (Computable.const (α := Nat) 0).partrec) with ⟨e, he⟩
    refine ⟨e, fun k => ⟨0, by rw [he]; exact Part.mem_some _, rfl, ?_⟩⟩
    cases hopt : Nat.Partrec.Code.evaln k c 0 with
    | none => rfl
    | some x =>
      exfalso
      apply hndom
      exact Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_sound hopt⟩

private theorem not_re_hasRecOmegaProofNotHalts : ¬ REPred HasRecOmegaProofNotHalts := by
  intro hre
  have hEq : HasRecOmegaProofNotHalts = (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    funext c
    exact propext (hasRecOmegaProofNotHalts_iff c)
  rw [hEq] at hre
  exact ComputablePred.halting_problem_not_re 0 hre

private theorem re_theory_incomplete_sound
    (T : Nat.Partrec.Code → Prop) (hre : REPred T)
    (hsound : ∀ c : Nat.Partrec.Code, T c → HasRecOmegaProofNotHalts c) :
    ∃ c : Nat.Partrec.Code, HasRecOmegaProofNotHalts c ∧ ¬ T c := by
  by_contra hno
  have hall : ∀ c : Nat.Partrec.Code, HasRecOmegaProofNotHalts c → T c := by
    intro c hc
    by_contra hnt
    exact hno ⟨c, hc, hnt⟩
  have hEq : T = HasRecOmegaProofNotHalts := by
    funext c
    exact propext ⟨hsound c, hall c⟩
  rw [hEq] at hre
  exact not_re_hasRecOmegaProofNotHalts hre

private theorem re_theory_incomplete_consistent
    (T_pos T_neg : Nat.Partrec.Code → Prop) (hre : REPred T_pos)
    (hcons : ∀ c : Nat.Partrec.Code, ¬ (T_pos c ∧ T_neg c))
    (hsig1 : ∀ c : Nat.Partrec.Code, (c.eval 0).Dom → T_neg c) :
    ∃ c : Nat.Partrec.Code, HasRecOmegaProofNotHalts c ∧ ¬ T_pos c := by
  apply re_theory_incomplete_sound T_pos hre
  intro c hpos
  rw [hasRecOmegaProofNotHalts_iff]
  intro hdom
  exact hcons c ⟨hpos, hsig1 c hdom⟩

/-! ### Section 6: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_264201.main :=
  ⟨⟨ordLt_acc, fun _ _ _ h => isRecOmegaProof_to_omegaProv h,
    fun _ _ h => omegaProv_sound h,
    fun _ _ _ _ _ h1 h2 => isRecOmegaProof_consistent h1 h2⟩,
   ⟨omegaProv_complete,
    fun φ => ⟨fun ⟨_, h⟩ => omegaProv_sound h,
      fun h => let ⟨b, hb⟩ := omegaProv_complete φ h; ⟨(qDepth φ, b), hb⟩⟩,
    sep_omegaRule_from_finProv⟩,
   ⟨fun φ hq h => ⟨qfHeight φ, qfProofCode Fin.elim0 φ, isRecOmegaProof_qf φ hq h⟩,
    recOmega_complete_pi01,
    recOmega_complete_pi02⟩,
   hasRecOmegaProofNotHalts_iff,
   ⟨not_re_hasRecOmegaProofNotHalts,
    re_theory_incomplete_sound,
    re_theory_incomplete_consistent⟩⟩
