import OMAStatements.S_mo_265087

open OMA.S_mo_265087

/-! ### Section 1: Basic Substitution, Free-Variable, and Kripke-Semantics Lemmas -/

private theorem substTerm_var_self (x : Nat) : ∀ t : Term, substTerm x (.var x) t = t
  | .var y => by
    dsimp only [substTerm]
    by_cases h : y = x
    · subst h; rw [if_pos rfl]
    · rw [if_neg h]
  | .zero => rfl
  | .succ t => by dsimp only [substTerm]; rw [substTerm_var_self x t]
  | .add t1 t2 => by dsimp only [substTerm]; rw [substTerm_var_self x t1, substTerm_var_self x t2]
  | .mul t1 t2 => by dsimp only [substTerm]; rw [substTerm_var_self x t1, substTerm_var_self x t2]

private theorem freeFor_var_self (x : Nat) : ∀ φ : Form, freeFor x (.var x) φ = true
  | .eq _ _ => rfl
  | .lt _ _ => rfl
  | .pred _ _ => rfl
  | .bot => rfl
  | .and φ ψ => by
    dsimp only [freeFor]
    rw [freeFor_var_self x φ, freeFor_var_self x ψ]; rfl
  | .or φ ψ => by
    dsimp only [freeFor]
    rw [freeFor_var_self x φ, freeFor_var_self x ψ]; rfl
  | .imp φ ψ => by
    dsimp only [freeFor]
    rw [freeFor_var_self x φ, freeFor_var_self x ψ]; rfl
  | .all y φ => by
    dsimp only [freeFor]
    by_cases h : y = x
    · rw [if_pos h]
    · rw [if_neg h, freeFor_var_self x φ]
      dsimp only [varInTerm]
      have hne : x ≠ y := fun heq => h heq.symm
      rw [decide_eq_false hne]
      rfl
  | .ex y φ => by
    dsimp only [freeFor]
    by_cases h : y = x
    · rw [if_pos h]
    · rw [if_neg h, freeFor_var_self x φ]
      dsimp only [varInTerm]
      have hne : x ≠ y := fun heq => h heq.symm
      rw [decide_eq_false hne]
      rfl

private theorem substForm_var_self (x : Nat) : ∀ φ : Form, substForm x (.var x) φ = φ
  | .eq t1 t2 => by dsimp only [substForm]; rw [substTerm_var_self, substTerm_var_self]
  | .lt t1 t2 => by dsimp only [substForm]; rw [substTerm_var_self, substTerm_var_self]
  | .pred _ t => by dsimp only [substForm]; rw [substTerm_var_self]
  | .bot => rfl
  | .and φ ψ => by dsimp only [substForm]; rw [substForm_var_self x φ, substForm_var_self x ψ]
  | .or φ ψ => by dsimp only [substForm]; rw [substForm_var_self x φ, substForm_var_self x ψ]
  | .imp φ ψ => by dsimp only [substForm]; rw [substForm_var_self x φ, substForm_var_self x ψ]
  | .all y φ => by
    dsimp only [substForm]
    by_cases h : y = x
    · rw [if_pos h]
    · rw [if_neg h, substForm_var_self x φ]
  | .ex y φ => by
    dsimp only [substForm]
    by_cases h : y = x
    · rw [if_pos h]
    · rw [if_neg h, substForm_var_self x φ]

private theorem freeIn_negTrans (y : Nat) : ∀ φ : Form, freeIn y (negTrans φ) = freeIn y φ
  | .eq t1 t2 => by
    dsimp only [negTrans, neg, freeIn]
    simp only [Bool.or_false]
  | .lt t1 t2 => by
    dsimp only [negTrans, neg, freeIn]
    simp only [Bool.or_false]
  | .pred _ t => by
    dsimp only [negTrans, neg, freeIn]
    simp only [Bool.or_false]
  | .bot => rfl
  | .and φ ψ => by
    dsimp only [negTrans, freeIn]
    rw [freeIn_negTrans y φ, freeIn_negTrans y ψ]
  | .or φ ψ => by
    dsimp only [negTrans, neg, freeIn]
    rw [freeIn_negTrans y φ, freeIn_negTrans y ψ]
    simp only [Bool.or_false]
  | .imp φ ψ => by
    dsimp only [negTrans, freeIn]
    rw [freeIn_negTrans y φ, freeIn_negTrans y ψ]
  | .all x φ => by
    dsimp only [negTrans, freeIn]
    by_cases h : x = y
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, freeIn_negTrans y φ]
  | .ex x φ => by
    dsimp only [negTrans, neg, freeIn]
    simp only [Bool.or_false]
    by_cases h : x = y
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, freeIn_negTrans y φ]

private theorem freeFor_negTrans (x : Nat) (s : Term) :
    ∀ φ : Form, freeFor x s (negTrans φ) = freeFor x s φ
  | .eq _ _ => rfl
  | .lt _ _ => rfl
  | .pred _ _ => rfl
  | .bot => rfl
  | .and φ ψ => by
    dsimp only [negTrans, freeFor]
    rw [freeFor_negTrans x s φ, freeFor_negTrans x s ψ]
  | .or φ ψ => by
    dsimp only [negTrans, neg, freeFor]
    rw [freeFor_negTrans x s φ, freeFor_negTrans x s ψ]
    simp only [Bool.and_true]
  | .imp φ ψ => by
    dsimp only [negTrans, freeFor]
    rw [freeFor_negTrans x s φ, freeFor_negTrans x s ψ]
  | .all y φ => by
    dsimp only [negTrans, freeFor]
    by_cases h : y = x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, freeIn_negTrans, freeFor_negTrans x s φ]
  | .ex y φ => by
    dsimp only [negTrans, neg, freeFor]
    simp only [Bool.and_true]
    by_cases h : y = x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      have hfi : freeIn x (.imp (negTrans φ) .bot) = freeIn x φ := by
        dsimp only [freeIn]
        rw [freeIn_negTrans, Bool.or_false]
      rw [hfi, freeFor_negTrans x s φ]

private theorem substForm_negTrans (x : Nat) (s : Term) :
    ∀ φ : Form, substForm x s (negTrans φ) = negTrans (substForm x s φ)
  | .eq _ _ => rfl
  | .lt _ _ => rfl
  | .pred _ _ => rfl
  | .bot => rfl
  | .and φ ψ => by
    dsimp only [negTrans, substForm]
    rw [substForm_negTrans x s φ, substForm_negTrans x s ψ]
  | .or φ ψ => by
    dsimp only [negTrans, neg, substForm]
    rw [substForm_negTrans x s φ, substForm_negTrans x s ψ]
  | .imp φ ψ => by
    dsimp only [negTrans, substForm]
    rw [substForm_negTrans x s φ, substForm_negTrans x s ψ]
  | .all y φ => by
    dsimp only [negTrans, substForm]
    by_cases h : y = x
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, substForm_negTrans x s φ]; rfl
  | .ex y φ => by
    dsimp only [negTrans, neg, substForm]
    by_cases h : y = x
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h, substForm_negTrans x s φ]; rfl

/-! ### Section 2: Kripke Soundness and Part 1 -/

private theorem intProv_to_classProv {Γ : Form → Prop} {φ : Form} (h : IntProv Γ φ) :
    ClassProv Γ φ := by
  induction h with
  | ax h => exact ClassProv.ax h
  | k φ ψ => exact ClassProv.k φ ψ
  | s φ ψ χ => exact ClassProv.s φ ψ χ
  | andIntro φ ψ => exact ClassProv.andIntro φ ψ
  | andLeft φ ψ => exact ClassProv.andLeft φ ψ
  | andRight φ ψ => exact ClassProv.andRight φ ψ
  | orLeft φ ψ => exact ClassProv.orLeft φ ψ
  | orRight φ ψ => exact ClassProv.orRight φ ψ
  | orElim φ ψ χ => exact ClassProv.orElim φ ψ χ
  | exFalso φ => exact ClassProv.exFalso φ
  | allInst x t φ hf => exact ClassProv.allInst x t φ hf
  | allGen hfr _ ih => exact ClassProv.allGen hfr ih
  | exIntro x t φ hf => exact ClassProv.exIntro x t φ hf
  | exElim hfr _ ih => exact ClassProv.exElim hfr ih
  | mp _ _ ih1 ih2 => exact ClassProv.mp ih1 ih2

private theorem forces_mono (M : KripkeModel) :
    ∀ (φ : Form) {u v : M.W} (env : Nat → M.D), M.le u v → Forces M u env φ → Forces M v env φ
  | .eq _ _, _, _, _, hle, h => M.eq_mono hle h
  | .lt _ _, _, _, _, hle, h => M.lt_mono hle h
  | .pred _ _, _, _, _, hle, h => M.pred_mono hle h
  | .bot, _, _, _, _, h => False.elim h
  | .and φ ψ, _, _, env, hle, ⟨h1, h2⟩ =>
    ⟨forces_mono M φ env hle h1, forces_mono M ψ env hle h2⟩
  | .or φ ψ, _, _, env, hle, h =>
    match h with
    | Or.inl h1 => Or.inl (forces_mono M φ env hle h1)
    | Or.inr h2 => Or.inr (forces_mono M ψ env hle h2)
  | .imp _ _, _, _, _, hle, h =>
    fun w hvw hw => h w (M.le_trans hle hvw) hw
  | .all _ _, _, _, _, hle, h =>
    fun w hvw a => h w (M.le_trans hle hvw) a
  | .ex x φ, _, _, env, hle, ⟨a, ha⟩ =>
    ⟨a, forces_mono M φ (envSet x a env) hle ha⟩

private theorem evalKripkeTerm_envSet_unused (M : KripkeModel) (y : Nat) (a : M.D)
    (env : Nat → M.D) :
    ∀ t : Term, varInTerm y t = false →
      evalKripkeTerm M (envSet y a env) t = evalKripkeTerm M env t
  | .var x, hv => by
    dsimp only [varInTerm] at hv
    have hne : x ≠ y := of_decide_eq_false hv
    dsimp only [evalKripkeTerm, envSet]
    rw [if_neg hne]
  | .zero, _ => rfl
  | .succ t, hv => by
    dsimp only [evalKripkeTerm]
    rw [evalKripkeTerm_envSet_unused M y a env t hv]
  | .add t1 t2, hv => by
    dsimp only [varInTerm] at hv
    have h1 : varInTerm y t1 = false := by
      cases h : varInTerm y t1
      · rfl
      · rw [h] at hv; exact Bool.noConfusion (hv)
    have h2 : varInTerm y t2 = false := by
      cases h : varInTerm y t2
      · rfl
      · rw [h, Bool.or_true] at hv; exact Bool.noConfusion (hv)
    dsimp only [evalKripkeTerm]
    rw [evalKripkeTerm_envSet_unused M y a env t1 h1, evalKripkeTerm_envSet_unused M y a env t2 h2]
  | .mul t1 t2, hv => by
    dsimp only [varInTerm] at hv
    have h1 : varInTerm y t1 = false := by
      cases h : varInTerm y t1
      · rfl
      · rw [h] at hv; exact Bool.noConfusion (hv)
    have h2 : varInTerm y t2 = false := by
      cases h : varInTerm y t2
      · rfl
      · rw [h, Bool.or_true] at hv; exact Bool.noConfusion (hv)
    dsimp only [evalKripkeTerm]
    rw [evalKripkeTerm_envSet_unused M y a env t1 h1, evalKripkeTerm_envSet_unused M y a env t2 h2]

private theorem forces_envSet_unused (M : KripkeModel) (y : Nat) (a : M.D) :
    ∀ (φ : Form) (w : M.W) (env : Nat → M.D), freeIn y φ = false →
      (Forces M w (envSet y a env) φ ↔ Forces M w env φ)
  | .eq t1 t2, _, env, hf => by
    dsimp only [freeIn] at hf
    have h1 : varInTerm y t1 = false := by
      cases h : varInTerm y t1
      · rfl
      · rw [h] at hf; exact Bool.noConfusion (hf)
    have h2 : varInTerm y t2 = false := by
      cases h : varInTerm y t2
      · rfl
      · rw [h, Bool.or_true] at hf; exact Bool.noConfusion (hf)
    dsimp only [Forces]
    rw [evalKripkeTerm_envSet_unused M y a env t1 h1, evalKripkeTerm_envSet_unused M y a env t2 h2]
  | .lt t1 t2, _, env, hf => by
    dsimp only [freeIn] at hf
    have h1 : varInTerm y t1 = false := by
      cases h : varInTerm y t1
      · rfl
      · rw [h] at hf; exact Bool.noConfusion (hf)
    have h2 : varInTerm y t2 = false := by
      cases h : varInTerm y t2
      · rfl
      · rw [h, Bool.or_true] at hf; exact Bool.noConfusion (hf)
    dsimp only [Forces]
    rw [evalKripkeTerm_envSet_unused M y a env t1 h1, evalKripkeTerm_envSet_unused M y a env t2 h2]
  | .pred _ t, _, env, hf => by
    dsimp only [Forces]
    rw [evalKripkeTerm_envSet_unused M y a env t hf]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, w, env, hf => by
    dsimp only [freeIn] at hf
    have h1 : freeIn y φ = false := by
      cases h : freeIn y φ
      · rfl
      · rw [h] at hf; exact Bool.noConfusion (hf)
    have h2 : freeIn y ψ = false := by
      cases h : freeIn y ψ
      · rfl
      · rw [h, Bool.or_true] at hf; exact Bool.noConfusion (hf)
    dsimp only [Forces]
    rw [forces_envSet_unused M y a φ w env h1, forces_envSet_unused M y a ψ w env h2]
  | .or φ ψ, w, env, hf => by
    dsimp only [freeIn] at hf
    have h1 : freeIn y φ = false := by
      cases h : freeIn y φ
      · rfl
      · rw [h] at hf; exact Bool.noConfusion (hf)
    have h2 : freeIn y ψ = false := by
      cases h : freeIn y ψ
      · rfl
      · rw [h, Bool.or_true] at hf; exact Bool.noConfusion (hf)
    dsimp only [Forces]
    rw [forces_envSet_unused M y a φ w env h1, forces_envSet_unused M y a ψ w env h2]
  | .imp φ ψ, w, env, hf => by
    dsimp only [freeIn] at hf
    have h1 : freeIn y φ = false := by
      cases h : freeIn y φ
      · rfl
      · rw [h] at hf; exact Bool.noConfusion (hf)
    have h2 : freeIn y ψ = false := by
      cases h : freeIn y ψ
      · rfl
      · rw [h, Bool.or_true] at hf; exact Bool.noConfusion (hf)
    dsimp only [Forces]
    constructor
    · intro h v hle hv
      exact (forces_envSet_unused M y a ψ v env h2).mp
        (h v hle ((forces_envSet_unused M y a φ v env h1).mpr hv))
    · intro h v hle hv
      exact (forces_envSet_unused M y a ψ v env h2).mpr
        (h v hle ((forces_envSet_unused M y a φ v env h1).mp hv))
  | .all x φ, w, env, hf => by
    dsimp only [freeIn] at hf
    dsimp only [Forces]
    by_cases hxy : x = y
    · subst hxy
      have hset : ∀ b : M.D, envSet x b (envSet x a env) = envSet x b env := by
        intro b; funext z; dsimp only [envSet]
        by_cases hz : z = x
        · rw [if_pos hz, if_pos hz]
        · rw [if_neg hz, if_neg hz, if_neg hz]
      constructor
      · intro h v hle b; rw [← hset b]; exact h v hle b
      · intro h v hle b; rw [hset b]; exact h v hle b
    · rw [if_neg hxy] at hf
      have hcomm : ∀ b : M.D, envSet x b (envSet y a env) = envSet y a (envSet x b env) := by
        intro b; funext z; dsimp only [envSet]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos rfl, if_neg hxy, if_pos rfl]
        · rw [if_neg hzx]
          by_cases hzy : z = y
          · rw [if_pos hzy, if_pos hzy]
          · rw [if_neg hzy, if_neg hzy, if_neg hzx]
      constructor
      · intro h v hle b
        have hv := h v hle b
        rw [hcomm b] at hv
        exact (forces_envSet_unused M y a φ v (envSet x b env) hf).mp hv
      · intro h v hle b
        rw [hcomm b]
        exact (forces_envSet_unused M y a φ v (envSet x b env) hf).mpr (h v hle b)
  | .ex x φ, w, env, hf => by
    dsimp only [freeIn] at hf
    dsimp only [Forces]
    by_cases hxy : x = y
    · subst hxy
      have hset : ∀ b : M.D, envSet x b (envSet x a env) = envSet x b env := by
        intro b; funext z; dsimp only [envSet]
        by_cases hz : z = x
        · rw [if_pos hz, if_pos hz]
        · rw [if_neg hz, if_neg hz, if_neg hz]
      constructor
      · rintro ⟨b, hb⟩; rw [hset b] at hb; exact ⟨b, hb⟩
      · rintro ⟨b, hb⟩; exact ⟨b, by rw [hset b]; exact hb⟩
    · rw [if_neg hxy] at hf
      have hcomm : ∀ b : M.D, envSet x b (envSet y a env) = envSet y a (envSet x b env) := by
        intro b; funext z; dsimp only [envSet]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos rfl, if_neg hxy, if_pos rfl]
        · rw [if_neg hzx]
          by_cases hzy : z = y
          · rw [if_pos hzy, if_pos hzy]
          · rw [if_neg hzy, if_neg hzy, if_neg hzx]
      constructor
      · rintro ⟨b, hb⟩
        rw [hcomm b] at hb
        exact ⟨b, (forces_envSet_unused M y a φ w (envSet x b env) hf).mp hb⟩
      · rintro ⟨b, hb⟩
        refine ⟨b, ?_⟩
        rw [hcomm b]
        exact (forces_envSet_unused M y a φ w (envSet x b env) hf).mpr hb

private theorem evalKripkeTerm_subst (M : KripkeModel) (x : Nat) (s : Term) (env : Nat → M.D) :
    ∀ t : Term,
      evalKripkeTerm M env (substTerm x s t) =
      evalKripkeTerm M (envSet x (evalKripkeTerm M env s) env) t
  | .var y => by
    dsimp only [substTerm, evalKripkeTerm, envSet]
    by_cases h : y = x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; rfl
  | .zero => rfl
  | .succ t => by dsimp only [substTerm, evalKripkeTerm]; rw [evalKripkeTerm_subst M x s env t]
  | .add t1 t2 => by
    dsimp only [substTerm, evalKripkeTerm]
    rw [evalKripkeTerm_subst M x s env t1, evalKripkeTerm_subst M x s env t2]
  | .mul t1 t2 => by
    dsimp only [substTerm, evalKripkeTerm]
    rw [evalKripkeTerm_subst M x s env t1, evalKripkeTerm_subst M x s env t2]

private theorem forces_subst (M : KripkeModel) (x : Nat) (s : Term) :
    ∀ (φ : Form) (w : M.W) (env : Nat → M.D), freeFor x s φ = true →
      (Forces M w env (substForm x s φ) ↔ Forces M w (envSet x (evalKripkeTerm M env s) env) φ)
  | .eq t1 t2, _, env, _ => by
    dsimp only [substForm, Forces]
    rw [evalKripkeTerm_subst, evalKripkeTerm_subst]
  | .lt t1 t2, _, env, _ => by
    dsimp only [substForm, Forces]
    rw [evalKripkeTerm_subst, evalKripkeTerm_subst]
  | .pred _ t, _, env, _ => by
    dsimp only [substForm, Forces]
    rw [evalKripkeTerm_subst]
  | .bot, _, _, _ => Iff.rfl
  | .and φ ψ, w, env, hf => by
    dsimp only [freeFor] at hf
    rcases Bool.and_eq_true_iff.mp hf with ⟨h1, h2⟩
    dsimp only [substForm, Forces]
    rw [forces_subst M x s φ w env h1, forces_subst M x s ψ w env h2]
  | .or φ ψ, w, env, hf => by
    dsimp only [freeFor] at hf
    rcases Bool.and_eq_true_iff.mp hf with ⟨h1, h2⟩
    dsimp only [substForm, Forces]
    rw [forces_subst M x s φ w env h1, forces_subst M x s ψ w env h2]
  | .imp φ ψ, w, env, hf => by
    dsimp only [freeFor] at hf
    rcases Bool.and_eq_true_iff.mp hf with ⟨h1, h2⟩
    dsimp only [substForm, Forces]
    constructor
    · intro h v hle hv
      exact (forces_subst M x s ψ v env h2).mp (h v hle ((forces_subst M x s φ v env h1).mpr hv))
    · intro h v hle hv
      exact (forces_subst M x s ψ v env h2).mpr (h v hle ((forces_subst M x s φ v env h1).mp hv))
  | .all y φ, w, env, hf => by
    dsimp only [freeFor] at hf
    dsimp only [substForm, Forces]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      dsimp only [Forces]
      have hset : ∀ a : M.D, envSet y a (envSet y (evalKripkeTerm M env s) env) = envSet y a env := by
        intro a; funext z; dsimp only [envSet]
        by_cases hz : z = y
        · rw [if_pos hz, if_pos hz]
        · rw [if_neg hz, if_neg hz, if_neg hz]
      constructor
      · intro h v hle a; rw [hset a]; exact h v hle a
      · intro h v hle a; rw [← hset a]; exact h v hle a
    · rw [if_neg hyx] at hf ⊢
      rcases Bool.and_eq_true_iff.mp hf with ⟨hor, hff⟩
      dsimp only [Forces]
      have hcomm : ∀ a : M.D,
          envSet y a (envSet x (evalKripkeTerm M env s) env) =
          envSet x (evalKripkeTerm M env s) (envSet y a env) := by
        intro a; funext z; dsimp only [envSet]
        by_cases hzy : z = y
        · subst hzy; rw [if_pos rfl, if_neg hyx, if_pos rfl]
        · rw [if_neg hzy]
          by_cases hzx : z = x
          · rw [if_pos hzx, if_pos hzx]
          · rw [if_neg hzx, if_neg hzx, if_neg hzy]
      rcases Bool.or_eq_true_iff.mp hor with hny | hnx
      · have hvy : varInTerm y s = false := by
          cases h : varInTerm y s
          · rfl
          · rw [h] at hny; exact False.elim (Bool.false_ne_true hny)
        constructor
        · intro h v hle a
          rw [hcomm a, ← evalKripkeTerm_envSet_unused M y a env s hvy]
          exact (forces_subst M x s φ v (envSet y a env) hff).mp (h v hle a)
        · intro h v hle a
          have hv := h v hle a
          rw [hcomm a, ← evalKripkeTerm_envSet_unused M y a env s hvy] at hv
          exact (forces_subst M x s φ v (envSet y a env) hff).mpr hv
      · have hfx : freeIn x φ = false := by
          cases h : freeIn x φ
          · rfl
          · rw [h] at hnx; exact False.elim (Bool.false_ne_true hnx)
        constructor
        · intro h v hle a
          rw [hcomm a]
          have h1 := (forces_subst M x s φ v (envSet y a env) hff).mp (h v hle a)
          have h2 := (forces_envSet_unused M x (evalKripkeTerm M (envSet y a env) s) φ v (envSet y a env) hfx).mp h1
          exact (forces_envSet_unused M x (evalKripkeTerm M env s) φ v (envSet y a env) hfx).mpr h2
        · intro h v hle a
          have h1 := h v hle a
          rw [hcomm a] at h1
          have h2 := (forces_envSet_unused M x (evalKripkeTerm M env s) φ v (envSet y a env) hfx).mp h1
          have h3 := (forces_envSet_unused M x (evalKripkeTerm M (envSet y a env) s) φ v (envSet y a env) hfx).mpr h2
          exact (forces_subst M x s φ v (envSet y a env) hff).mpr h3
  | .ex y φ, w, env, hf => by
    dsimp only [freeFor] at hf
    dsimp only [substForm, Forces]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      dsimp only [Forces]
      have hset : ∀ a : M.D, envSet y a (envSet y (evalKripkeTerm M env s) env) = envSet y a env := by
        intro a; funext z; dsimp only [envSet]
        by_cases hz : z = y
        · rw [if_pos hz, if_pos hz]
        · rw [if_neg hz, if_neg hz, if_neg hz]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a, by rw [hset a]; exact ha⟩
      · rintro ⟨a, ha⟩; rw [hset a] at ha; exact ⟨a, ha⟩
    · rw [if_neg hyx] at hf ⊢
      rcases Bool.and_eq_true_iff.mp hf with ⟨hor, hff⟩
      dsimp only [Forces]
      have hcomm : ∀ a : M.D,
          envSet y a (envSet x (evalKripkeTerm M env s) env) =
          envSet x (evalKripkeTerm M env s) (envSet y a env) := by
        intro a; funext z; dsimp only [envSet]
        by_cases hzy : z = y
        · subst hzy; rw [if_pos rfl, if_neg hyx, if_pos rfl]
        · rw [if_neg hzy]
          by_cases hzx : z = x
          · rw [if_pos hzx, if_pos hzx]
          · rw [if_neg hzx, if_neg hzx, if_neg hzy]
      rcases Bool.or_eq_true_iff.mp hor with hny | hnx
      · have hvy : varInTerm y s = false := by
          cases h : varInTerm y s
          · rfl
          · rw [h] at hny; exact False.elim (Bool.false_ne_true hny)
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨a, ?_⟩
          rw [hcomm a, ← evalKripkeTerm_envSet_unused M y a env s hvy]
          exact (forces_subst M x s φ w (envSet y a env) hff).mp ha
        · rintro ⟨a, ha⟩
          rw [hcomm a, ← evalKripkeTerm_envSet_unused M y a env s hvy] at ha
          exact ⟨a, (forces_subst M x s φ w (envSet y a env) hff).mpr ha⟩
      · have hfx : freeIn x φ = false := by
          cases h : freeIn x φ
          · rfl
          · rw [h] at hnx; exact False.elim (Bool.false_ne_true hnx)
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨a, ?_⟩
          rw [hcomm a]
          have h1 := (forces_subst M x s φ w (envSet y a env) hff).mp ha
          have h2 := (forces_envSet_unused M x (evalKripkeTerm M (envSet y a env) s) φ w (envSet y a env) hfx).mp h1
          exact (forces_envSet_unused M x (evalKripkeTerm M env s) φ w (envSet y a env) hfx).mpr h2
        · rintro ⟨a, ha⟩
          rw [hcomm a] at ha
          have h2 := (forces_envSet_unused M x (evalKripkeTerm M env s) φ w (envSet y a env) hfx).mp ha
          have h3 := (forces_envSet_unused M x (evalKripkeTerm M (envSet y a env) s) φ w (envSet y a env) hfx).mpr h2
          exact ⟨a, (forces_subst M x s φ w (envSet y a env) hff).mpr h3⟩

private theorem kripke_sound (M : KripkeModel) (Γ : Form → Prop) (φ : Form)
    (h : IntProv Γ φ) (hΓ : ∀ γ, Γ γ → ∀ w env, Forces M w env γ) :
    ∀ w env, Forces M w env φ := by
  induction h with
  | ax hγ => exact hΓ _ hγ
  | k φ _ =>
    intro w env v _ hv u hvu _
    exact forces_mono M φ env hvu hv
  | s _ _ _ =>
    intro w env v _ h1 u hvu h2 z huz hz
    exact h1 z (M.le_trans hvu huz) hz z (M.le_refl z) (h2 z huz hz)
  | andIntro φ _ =>
    intro w env v _ hv u hvu hu
    exact ⟨forces_mono M φ env hvu hv, hu⟩
  | andLeft _ _ =>
    intro _ _ _ _ h; exact h.1
  | andRight _ _ =>
    intro _ _ _ _ h; exact h.2
  | orLeft _ _ =>
    intro _ _ _ _ h; exact Or.inl h
  | orRight _ _ =>
    intro _ _ _ _ h; exact Or.inr h
  | orElim _ _ _ =>
    intro _ _ v _ h1 u hvu h2 z huz hz
    rcases hz with hφ | hψ
    · exact h1 z (M.le_trans hvu huz) hφ
    · exact h2 z huz hψ
  | exFalso _ =>
    intro _ _ _ _ h; exact False.elim h
  | allInst x t φ hf =>
    intro _ env v _ hv
    exact (forces_subst M x t φ v env hf).mpr (hv v (M.le_refl v) (evalKripkeTerm M env t))
  | allGen hfr _ ih =>
    intro w env v _ hv u hvu a
    have hvu' : Forces M u (envSet _ a env) _ :=
      (forces_envSet_unused M _ a _ u env hfr).mpr (forces_mono M _ env hvu hv)
    exact ih u (envSet _ a env) u (M.le_refl u) hvu'
  | exIntro x t φ hf =>
    intro _ env v _ hv
    exact ⟨evalKripkeTerm M env t, (forces_subst M x t φ v env hf).mp hv⟩
  | exElim hfr _ ih =>
    intro _ env v _ ⟨a, ha⟩
    exact (forces_envSet_unused M _ a _ v env hfr).mp (ih v (envSet _ a env) v (M.le_refl v) ha)
  | mp _ _ ih1 ih2 =>
    intro w env
    exact ih1 w env w (M.le_refl w) (ih2 w env)

/-! ### Section 3: Intuitionistic Hilbert Combinator Toolkit -/

private theorem int_id {Γ : Form → Prop} (φ : Form) : IntProv Γ (.imp φ φ) :=
  IntProv.mp (IntProv.mp (IntProv.s φ (.imp φ φ) φ) (IntProv.k φ (.imp φ φ))) (IntProv.k φ φ)

private theorem int_comp {Γ : Form → Prop} {φ ψ χ : Form}
    (h1 : IntProv Γ (.imp φ ψ)) (h2 : IntProv Γ (.imp ψ χ)) : IntProv Γ (.imp φ χ) :=
  IntProv.mp (IntProv.mp (IntProv.s φ ψ χ) (IntProv.mp (IntProv.k _ φ) h2)) h1

private theorem int_flip {Γ : Form → Prop} {φ ψ χ : Form}
    (h : IntProv Γ (.imp φ (.imp ψ χ))) : IntProv Γ (.imp ψ (.imp φ χ)) :=
  IntProv.mp
    (IntProv.mp (IntProv.s ψ (.imp φ ψ) (.imp φ χ))
      (IntProv.mp (IntProv.k _ ψ) (IntProv.mp (IntProv.s φ ψ χ) h)))
    (IntProv.k ψ φ)

private theorem int_curry {Γ : Form → Prop} {φ ψ χ : Form}
    (h : IntProv Γ (.imp (.and φ ψ) χ)) : IntProv Γ (.imp φ (.imp ψ χ)) :=
  IntProv.mp
    (IntProv.mp (IntProv.s φ (.imp ψ (.and φ ψ)) (.imp ψ χ))
      (IntProv.mp (IntProv.k _ φ)
        (IntProv.mp (IntProv.s ψ (.and φ ψ) χ) (IntProv.mp (IntProv.k _ ψ) h))))
    (IntProv.andIntro φ ψ)

private theorem int_contrapose {Γ : Form → Prop} {φ ψ : Form}
    (h : IntProv Γ (.imp φ ψ)) : IntProv Γ (.imp (neg ψ) (neg φ)) :=
  int_curry (IntProv.mp (IntProv.mp (IntProv.s (.and (neg ψ) φ) ψ .bot)
    (IntProv.andLeft (neg ψ) φ)) (int_comp (IntProv.andRight (neg ψ) φ) h))

private theorem int_dni {Γ : Form → Prop} (φ : Form) : IntProv Γ (.imp φ (neg (neg φ))) :=
  int_flip (int_id (neg φ))

private theorem int_tne {Γ : Form → Prop} (φ : Form) : IntProv Γ (.imp (neg (neg (neg φ))) (neg φ)) :=
  int_contrapose (int_dni φ)

private theorem int_and_dne {Γ : Form → Prop} {φ ψ : Form}
    (h1 : IntProv Γ (.imp (neg (neg φ)) φ)) (h2 : IntProv Γ (.imp (neg (neg ψ)) ψ)) :
    IntProv Γ (.imp (neg (neg (.and φ ψ))) (.and φ ψ)) := by
  have p1 : IntProv Γ (.imp (neg (neg (.and φ ψ))) φ) :=
    int_comp (int_contrapose (int_contrapose (IntProv.andLeft φ ψ))) h1
  have p2 : IntProv Γ (.imp (neg (neg (.and φ ψ))) ψ) :=
    int_comp (int_contrapose (int_contrapose (IntProv.andRight φ ψ))) h2
  exact IntProv.mp (IntProv.mp (IntProv.s _ ψ (.and φ ψ)) (int_comp p1 (IntProv.andIntro φ ψ))) p2

private theorem int_imp_dne {Γ : Form → Prop} {φ ψ : Form}
    (h2 : IntProv Γ (.imp (neg (neg ψ)) ψ)) :
    IntProv Γ (.imp (neg (neg (.imp φ ψ))) (.imp φ ψ)) := by
  have hmain : IntProv Γ (.imp (.and φ (neg (neg (.imp φ ψ)))) (neg (neg ψ))) :=
    int_curry (IntProv.mp
      (IntProv.mp (IntProv.s (.and (.and φ (neg (neg (.imp φ ψ)))) (neg ψ)) (neg (.imp φ ψ)) .bot)
        (int_comp (IntProv.andLeft _ _) (IntProv.andRight φ _)))
      (int_curry (IntProv.mp
        (IntProv.mp (IntProv.s (.and (.and (.and φ (neg (neg (.imp φ ψ)))) (neg ψ)) (.imp φ ψ)) ψ .bot)
          (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))
        (IntProv.mp
          (IntProv.mp (IntProv.s (.and (.and (.and φ (neg (neg (.imp φ ψ)))) (neg ψ)) (.imp φ ψ)) φ ψ)
            (IntProv.andRight _ _))
          (int_comp (IntProv.andLeft _ _) (int_comp (IntProv.andLeft _ _) (IntProv.andLeft _ _)))))))
  exact int_flip (int_curry (int_comp hmain h2))

private theorem int_all_dne {Γ : Form → Prop} {x : Nat} {φ : Form}
    (h : IntProv Γ (.imp (neg (neg φ)) φ)) :
    IntProv Γ (.imp (neg (neg (.all x φ))) (.all x φ)) := by
  have h1 : IntProv Γ (.imp (neg (neg (.all x φ))) φ) :=
    int_comp (int_contrapose (int_contrapose
      (by
        have hi := IntProv.allInst (Γ := Γ) x (.var x) φ (freeFor_var_self x φ)
        rw [substForm_var_self] at hi
        exact hi))) h
  have hfr : freeIn x (neg (neg (.all x φ))) = false := by
    dsimp only [neg, freeIn]
    rw [if_pos rfl]
    rfl
  exact IntProv.allGen hfr h1

private theorem int_negTrans_dne {Γ : Form → Prop} :
    ∀ φ : Form, IntProv Γ (.imp (neg (neg (negTrans φ))) (negTrans φ))
  | .eq t1 t2 => int_tne (neg (.eq t1 t2))
  | .lt t1 t2 => int_tne (neg (.lt t1 t2))
  | .pred k t => int_tne (neg (.pred k t))
  | .bot =>
    int_comp (IntProv.mp (int_flip (int_id (neg (neg .bot)))) (int_id .bot)) (int_id .bot)
  | .and φ ψ => int_and_dne (int_negTrans_dne φ) (int_negTrans_dne ψ)
  | .or φ ψ => int_tne (.and (neg (negTrans φ)) (neg (negTrans ψ)))
  | .imp _ ψ => int_imp_dne (int_negTrans_dne ψ)
  | .all _ φ => int_all_dne (int_negTrans_dne φ)
  | .ex x φ => int_tne (.all x (neg (negTrans φ)))

private theorem int_iff_mp {Γ : Form → Prop} {φ ψ : Form} (h : IntProv Γ (iffForm φ ψ)) :
    IntProv Γ (.imp φ ψ) :=
  IntProv.mp (IntProv.andLeft _ _) h

private theorem int_iff_mpr {Γ : Form → Prop} {φ ψ : Form} (h : IntProv Γ (iffForm φ ψ)) :
    IntProv Γ (.imp ψ φ) :=
  IntProv.mp (IntProv.andRight _ _) h

private theorem int_iff_intro {Γ : Form → Prop} {φ ψ : Form}
    (h1 : IntProv Γ (.imp φ ψ)) (h2 : IntProv Γ (.imp ψ φ)) : IntProv Γ (iffForm φ ψ) :=
  IntProv.mp (IntProv.mp (IntProv.andIntro _ _) h1) h2

private theorem int_all_mono {Γ : Form → Prop} (x : Nat) {φ ψ : Form}
    (h : IntProv Γ (.imp φ ψ)) : IntProv Γ (.imp (.all x φ) (.all x ψ)) := by
  have hi := IntProv.allInst (Γ := Γ) x (.var x) φ (freeFor_var_self x φ)
  rw [substForm_var_self] at hi
  have hfr : freeIn x (.all x φ) = false := by dsimp only [freeIn]; rw [if_pos rfl]
  exact IntProv.allGen hfr (int_comp hi h)

private theorem int_dne_of_lem {Γ : Form → Prop} {φ : Form}
    (hlem : IntProv Γ (.or φ (neg φ))) : IntProv Γ (.imp (neg (neg φ)) φ) := by
  have h1 : IntProv Γ (.imp φ (.imp (neg (neg φ)) φ)) := IntProv.k φ (neg (neg φ))
  have h2 : IntProv Γ (.imp (neg φ) (.imp (neg (neg φ)) φ)) :=
    int_curry (int_comp
      (IntProv.mp (IntProv.mp (IntProv.s (.and (neg φ) (neg (neg φ))) (neg φ) .bot)
        (IntProv.andRight _ _)) (IntProv.andLeft _ _))
      (IntProv.exFalso φ))
  exact IntProv.mp (IntProv.mp (IntProv.mp (IntProv.orElim φ (neg φ) (.imp (neg (neg φ)) φ)) h1) h2) hlem

private theorem int_weaken {Γ Δ : Form → Prop} {φ : Form}
    (hsub : ∀ ψ, Γ ψ → Δ ψ) (h : IntProv Γ φ) : IntProv Δ φ := by
  induction h with
  | ax hγ => exact IntProv.ax (hsub _ hγ)
  | k φ ψ => exact IntProv.k φ ψ
  | s φ ψ χ => exact IntProv.s φ ψ χ
  | andIntro φ ψ => exact IntProv.andIntro φ ψ
  | andLeft φ ψ => exact IntProv.andLeft φ ψ
  | andRight φ ψ => exact IntProv.andRight φ ψ
  | orLeft φ ψ => exact IntProv.orLeft φ ψ
  | orRight φ ψ => exact IntProv.orRight φ ψ
  | orElim φ ψ χ => exact IntProv.orElim φ ψ χ
  | exFalso φ => exact IntProv.exFalso φ
  | allInst x t φ hf => exact IntProv.allInst x t φ hf
  | allGen hfr _ ih => exact IntProv.allGen hfr ih
  | exIntro x t φ hf => exact IntProv.exIntro x t φ hf
  | exElim hfr _ ih => exact IntProv.exElim hfr ih
  | mp _ _ ih1 ih2 => exact IntProv.mp ih1 ih2

private theorem int_cut_axioms {Γ Δ : Form → Prop} {φ : Form}
    (hΓ : ∀ ψ, Γ ψ → IntProv Δ ψ) (h : IntProv Γ φ) : IntProv Δ φ := by
  induction h with
  | ax hγ => exact hΓ _ hγ
  | k φ ψ => exact IntProv.k φ ψ
  | s φ ψ χ => exact IntProv.s φ ψ χ
  | andIntro φ ψ => exact IntProv.andIntro φ ψ
  | andLeft φ ψ => exact IntProv.andLeft φ ψ
  | andRight φ ψ => exact IntProv.andRight φ ψ
  | orLeft φ ψ => exact IntProv.orLeft φ ψ
  | orRight φ ψ => exact IntProv.orRight φ ψ
  | orElim φ ψ χ => exact IntProv.orElim φ ψ χ
  | exFalso φ => exact IntProv.exFalso φ
  | allInst x t φ hf => exact IntProv.allInst x t φ hf
  | allGen hfr _ ih => exact IntProv.allGen hfr ih
  | exIntro x t φ hf => exact IntProv.exIntro x t φ hf
  | exElim hfr _ ih => exact IntProv.exElim hfr ih
  | mp _ _ ih1 ih2 => exact IntProv.mp ih1 ih2

/-! ### Section 4: Part 2 — Full First-Order Gödel–Gentzen Negative Translation -/

private theorem classProv_to_intProv_negTrans {Γ : Form → Prop} {φ : Form}
    (h : ClassProv Γ φ) :
    IntProv (fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ) (negTrans φ) := by
  induction h with
  | ax hγ => exact IntProv.ax ⟨_, hγ, rfl⟩
  | k φ ψ => exact IntProv.k (negTrans φ) (negTrans ψ)
  | s φ ψ χ => exact IntProv.s (negTrans φ) (negTrans ψ) (negTrans χ)
  | andIntro φ ψ => exact IntProv.andIntro (negTrans φ) (negTrans ψ)
  | andLeft φ ψ => exact IntProv.andLeft (negTrans φ) (negTrans ψ)
  | andRight φ ψ => exact IntProv.andRight (negTrans φ) (negTrans ψ)
  | orLeft φ ψ =>
    -- `φ^N → ¬(¬φ^N ∧ ¬ψ^N)`
    exact int_curry (IntProv.mp
      (IntProv.mp (IntProv.s (.and (negTrans φ) (.and (neg (negTrans φ)) (neg (negTrans ψ)))) (negTrans φ) .bot)
        (int_comp (IntProv.andRight _ _) (IntProv.andLeft _ _)))
      (IntProv.andLeft _ _))
  | orRight φ ψ =>
    -- `ψ^N → ¬(¬φ^N ∧ ¬ψ^N)`
    exact int_curry (IntProv.mp
      (IntProv.mp (IntProv.s (.and (negTrans ψ) (.and (neg (negTrans φ)) (neg (negTrans ψ)))) (negTrans ψ) .bot)
        (int_comp (IntProv.andRight _ _) (IntProv.andRight _ _)))
      (IntProv.andLeft _ _))
  | orElim φ ψ χ =>
    -- `(φ^N → χ^N) → (ψ^N → χ^N) → ¬(¬φ^N ∧ ¬ψ^N) → χ^N`
    have h1 : IntProv (fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ)
        (.imp (.and (.and (.imp (negTrans φ) (negTrans χ)) (.imp (negTrans ψ) (negTrans χ)))
          (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) (neg (neg (negTrans χ)))) := by
      refine int_curry (IntProv.mp
        (IntProv.mp (IntProv.s _ (.and (neg (negTrans φ)) (neg (negTrans ψ))) .bot)
          (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))
        ?_)
      have hnp : IntProv (fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ)
          (.imp (.and (.and (.and (.imp (negTrans φ) (negTrans χ)) (.imp (negTrans ψ) (negTrans χ)))
          (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) (neg (negTrans χ))) (neg (negTrans φ))) :=
        int_curry (IntProv.mp
          (IntProv.mp (IntProv.s _ (negTrans χ) .bot)
            (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))
          (IntProv.mp
            (IntProv.mp (IntProv.s _ (negTrans φ) (negTrans χ))
              (int_comp (IntProv.andLeft _ _) (int_comp (IntProv.andLeft _ _)
                (int_comp (IntProv.andLeft _ _) (IntProv.andLeft _ _)))))
            (IntProv.andRight _ _)))
      have hnq : IntProv (fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ)
          (.imp (.and (.and (.and (.imp (negTrans φ) (negTrans χ)) (.imp (negTrans ψ) (negTrans χ)))
          (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) (neg (negTrans χ))) (neg (negTrans ψ))) :=
        int_curry (IntProv.mp
          (IntProv.mp (IntProv.s _ (negTrans χ) .bot)
            (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))
          (IntProv.mp
            (IntProv.mp (IntProv.s _ (negTrans ψ) (negTrans χ))
              (int_comp (IntProv.andLeft _ _) (int_comp (IntProv.andLeft _ _)
                (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))))
            (IntProv.andRight _ _)))
      exact IntProv.mp (IntProv.mp (IntProv.s _ (neg (negTrans ψ)) _)
        (int_comp hnp (IntProv.andIntro _ _))) hnq
    exact int_curry (int_curry (int_comp h1 (int_negTrans_dne χ)))
  | exFalso φ => exact IntProv.exFalso (negTrans φ)
  | dne φ => exact int_negTrans_dne φ
  | allInst x t φ hf =>
    have hi := IntProv.allInst (Γ := fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ) x t (negTrans φ)
      (by rw [freeFor_negTrans]; exact hf)
    rw [substForm_negTrans] at hi
    exact hi
  | allGen hfr _ ih =>
    exact IntProv.allGen (by rw [freeIn_negTrans]; exact hfr) ih
  | exIntro x t φ hf =>
    -- `(substForm x t φ)^N → ¬∀ x, ¬φ^N`
    have hi := IntProv.allInst (Γ := fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ) x t (neg (negTrans φ))
      (by
        dsimp only [neg, freeFor]
        rw [Bool.and_true, freeFor_negTrans]
        exact hf)
    dsimp only [neg, substForm] at hi
    rw [substForm_negTrans] at hi
    exact int_flip hi
  | @exElim x φ ψ hfr _ ih =>
    -- `ih : Γ^N ⊢ φ^N → ψ^N`, goal : `Γ^N ⊢ ¬(∀ x, ¬φ^N) → ψ^N`
    have hcontra : IntProv (fun θ => ∃ γ, Γ γ ∧ θ = negTrans γ)
        (.imp (neg (negTrans ψ)) (neg (negTrans φ))) := int_contrapose ih
    have hfr' : freeIn x (neg (negTrans ψ)) = false := by
      dsimp only [neg, freeIn]
      rw [freeIn_negTrans, hfr]
      rfl
    have hgen := IntProv.allGen hfr' hcontra
    exact int_comp (int_contrapose hgen) (int_negTrans_dne ψ)
  | mp _ _ ih1 ih2 => exact IntProv.mp ih1 ih2

private theorem class_iff_mp {Γ : Form → Prop} {φ ψ : Form} (h : ClassProv Γ (iffForm φ ψ)) :
    ClassProv Γ (.imp φ ψ) :=
  ClassProv.mp (ClassProv.andLeft _ _) h

private theorem class_iff_mpr {Γ : Form → Prop} {φ ψ : Form} (h : ClassProv Γ (iffForm φ ψ)) :
    ClassProv Γ (.imp ψ φ) :=
  ClassProv.mp (ClassProv.andRight _ _) h

private theorem class_iff_intro {Γ : Form → Prop} {φ ψ : Form}
    (h1 : ClassProv Γ (.imp φ ψ)) (h2 : ClassProv Γ (.imp ψ φ)) : ClassProv Γ (iffForm φ ψ) :=
  ClassProv.mp (ClassProv.mp (ClassProv.andIntro _ _) h1) h2

private theorem class_comp {Γ : Form → Prop} {φ ψ χ : Form}
    (h1 : ClassProv Γ (.imp φ ψ)) (h2 : ClassProv Γ (.imp ψ χ)) : ClassProv Γ (.imp φ χ) :=
  ClassProv.mp (ClassProv.mp (ClassProv.s φ ψ χ) (ClassProv.mp (ClassProv.k _ φ) h2)) h1

private theorem class_contrapose {Γ : Form → Prop} {φ ψ : Form}
    (h : ClassProv Γ (.imp φ ψ)) : ClassProv Γ (.imp (neg ψ) (neg φ)) := by
  have h' : IntProv Γ (.imp (.imp φ ψ) (.imp (neg ψ) (neg φ))) :=
    int_curry (int_curry (IntProv.mp
      (IntProv.mp (IntProv.s _ ψ .bot) (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))
      (IntProv.mp (IntProv.mp (IntProv.s _ φ ψ)
        (int_comp (IntProv.andLeft _ _) (IntProv.andLeft _ _)))
        (IntProv.andRight _ _))))
  exact ClassProv.mp (intProv_to_classProv h') h

private theorem class_and_congr {Γ : Form → Prop} {φ1 φ2 ψ1 ψ2 : Form}
    (h1 : ClassProv Γ (iffForm φ1 φ2)) (h2 : ClassProv Γ (iffForm ψ1 ψ2)) :
    ClassProv Γ (iffForm (.and φ1 ψ1) (.and φ2 ψ2)) := by
  have mk : ∀ {a1 a2 b1 b2 : Form},
      ClassProv Γ (.imp a1 a2) → ClassProv Γ (.imp b1 b2) →
      ClassProv Γ (.imp (.and a1 b1) (.and a2 b2)) := fun {a1 a2 b1 b2} ha hb =>
    ClassProv.mp (ClassProv.mp (ClassProv.s _ b2 (.and a2 b2))
      (class_comp (class_comp (ClassProv.andLeft a1 b1) ha) (ClassProv.andIntro a2 b2)))
      (class_comp (ClassProv.andRight a1 b1) hb)
  exact class_iff_intro (mk (class_iff_mp h1) (class_iff_mp h2))
    (mk (class_iff_mpr h1) (class_iff_mpr h2))

private theorem class_imp_congr {Γ : Form → Prop} {φ1 φ2 ψ1 ψ2 : Form}
    (h1 : ClassProv Γ (iffForm φ1 φ2)) (h2 : ClassProv Γ (iffForm ψ1 ψ2)) :
    ClassProv Γ (iffForm (.imp φ1 ψ1) (.imp φ2 ψ2)) := by
  have mk : ∀ {a1 a2 b1 b2 : Form},
      ClassProv Γ (.imp a2 a1) → ClassProv Γ (.imp b1 b2) →
      ClassProv Γ (.imp (.imp a1 b1) (.imp a2 b2)) := fun {a1 a2 b1 b2} ha hb =>
    ClassProv.mp (ClassProv.mp
      (intProv_to_classProv (int_curry (int_curry (int_curry (IntProv.mp
        (IntProv.mp (IntProv.s _ b1 b2)
          (int_comp (IntProv.andLeft _ _) (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _))))
        (IntProv.mp
          (IntProv.mp (IntProv.s _ a1 b1) (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))
          (IntProv.mp
            (IntProv.mp (IntProv.s _ a2 a1)
              (int_comp (IntProv.andLeft _ _) (int_comp (IntProv.andLeft _ _) (IntProv.andLeft _ _))))
            (IntProv.andRight _ _))))))))
      ha) hb
  exact class_iff_intro (mk (class_iff_mpr h1) (class_iff_mp h2))
    (mk (class_iff_mp h1) (class_iff_mpr h2))

private theorem class_all_congr {Γ : Form → Prop} (x : Nat) {φ ψ : Form}
    (h : ClassProv Γ (iffForm φ ψ)) : ClassProv Γ (iffForm (.all x φ) (.all x ψ)) := by
  have mk : ∀ {a b : Form}, ClassProv Γ (.imp a b) → ClassProv Γ (.imp (.all x a) (.all x b)) := by
    intro a b hab
    have hi := ClassProv.allInst (Γ := Γ) x (.var x) a (freeFor_var_self x a)
    rw [substForm_var_self] at hi
    have hfr : freeIn x (.all x a) = false := by dsimp only [freeIn]; rw [if_pos rfl]
    exact ClassProv.allGen hfr (class_comp hi hab)
  exact class_iff_intro (mk (class_iff_mp h)) (mk (class_iff_mpr h))

private theorem class_lem {Γ : Form → Prop} (φ : Form) : ClassProv Γ (.or φ (neg φ)) := by
  have h1 : IntProv Γ (.imp (neg (.or φ (neg φ))) (neg φ)) :=
    int_contrapose (IntProv.orLeft φ (neg φ))
  have h2 : IntProv Γ (.imp (neg (.or φ (neg φ))) (neg (neg φ))) :=
    int_contrapose (IntProv.orRight φ (neg φ))
  have hbot : IntProv Γ (neg (neg (.or φ (neg φ)))) :=
    IntProv.mp (IntProv.mp (IntProv.s (neg (.or φ (neg φ))) (neg φ) .bot) h2) h1
  exact ClassProv.mp (ClassProv.dne _) (intProv_to_classProv hbot)

private theorem classProv_negTrans_iff {Γ : Form → Prop} :
    ∀ φ : Form, ClassProv Γ (iffForm (negTrans φ) φ)
  | .eq t1 t2 => class_iff_intro (ClassProv.dne _) (intProv_to_classProv (int_dni _))
  | .lt t1 t2 => class_iff_intro (ClassProv.dne _) (intProv_to_classProv (int_dni _))
  | .pred k t => class_iff_intro (ClassProv.dne _) (intProv_to_classProv (int_dni _))
  | .bot => class_iff_intro (intProv_to_classProv (int_id .bot)) (intProv_to_classProv (int_id .bot))
  | .and φ ψ => class_and_congr (classProv_negTrans_iff φ) (classProv_negTrans_iff ψ)
  | .or φ ψ => by
    have ih1 := classProv_negTrans_iff (Γ := Γ) φ
    have ih2 := classProv_negTrans_iff (Γ := Γ) ψ
    -- `¬(¬φ^N ∧ ¬ψ^N) ↔ (φ ∨ ψ)`
    have hmp : ClassProv Γ (.imp (neg (.and (neg (negTrans φ)) (neg (negTrans ψ)))) (.or φ ψ)) := by
      have h1 : ClassProv Γ (.imp (neg (.or φ ψ)) (.and (neg (negTrans φ)) (neg (negTrans ψ)))) :=
        ClassProv.mp
          (ClassProv.mp (ClassProv.s _ (neg (negTrans ψ)) _)
            (class_comp (class_comp (intProv_to_classProv (int_contrapose (IntProv.orLeft φ ψ)))
              (class_contrapose (class_iff_mp ih1))) (ClassProv.andIntro _ _)))
          (class_comp (intProv_to_classProv (int_contrapose (IntProv.orRight φ ψ)))
            (class_contrapose (class_iff_mp ih2)))
      exact class_comp (class_contrapose h1) (ClassProv.dne _)
    have hmpr : ClassProv Γ (.imp (.or φ ψ) (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) := by
      have hl : ClassProv Γ (.imp φ (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) :=
        class_comp (class_iff_mpr ih1)
          (intProv_to_classProv (int_curry (IntProv.mp
            (IntProv.mp (IntProv.s _ (negTrans φ) .bot) (int_comp (IntProv.andRight _ _) (IntProv.andLeft _ _)))
            (IntProv.andLeft _ _))))
      have hr : ClassProv Γ (.imp ψ (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) :=
        class_comp (class_iff_mpr ih2)
          (intProv_to_classProv (int_curry (IntProv.mp
            (IntProv.mp (IntProv.s _ (negTrans ψ) .bot) (int_comp (IntProv.andRight _ _) (IntProv.andRight _ _)))
            (IntProv.andLeft _ _))))
      exact ClassProv.mp (ClassProv.mp (ClassProv.orElim φ ψ _) hl) hr
    exact class_iff_intro hmp hmpr
  | .imp φ ψ => class_imp_congr (classProv_negTrans_iff φ) (classProv_negTrans_iff ψ)
  | .all x φ => class_all_congr x (classProv_negTrans_iff φ)
  | .ex x φ => by
    have ih := classProv_negTrans_iff (Γ := Γ) φ
    have hmp : ClassProv Γ (.imp (neg (.all x (neg (negTrans φ)))) (.ex x φ)) := by
      have h1 : ClassProv Γ (.imp (neg (.ex x φ)) (.all x (neg (negTrans φ)))) := by
        have hfr : freeIn x (neg (.ex x φ)) = false := by
          dsimp only [neg, freeIn]; rw [if_pos rfl]; rfl
        have hstep : ClassProv Γ (.imp (neg (.ex x φ)) (neg (negTrans φ))) := by
          have hex := ClassProv.exIntro (Γ := Γ) x (.var x) φ (freeFor_var_self x φ)
          rw [substForm_var_self] at hex
          exact class_comp (class_contrapose hex) (class_contrapose (class_iff_mp ih))
        exact ClassProv.allGen hfr hstep
      exact class_comp (class_contrapose h1) (ClassProv.dne _)
    have hmpr : ClassProv Γ (.imp (.ex x φ) (neg (.all x (neg (negTrans φ))))) := by
      have hfr : freeIn x (neg (.all x (neg (negTrans φ)))) = false := by
        dsimp only [neg, freeIn]; rw [if_pos rfl]; rfl
      have hi := ClassProv.allInst (Γ := Γ) x (.var x) (neg (negTrans φ))
        (by dsimp only [neg, freeFor]; rw [Bool.and_true]; exact freeFor_var_self x (negTrans φ))
      dsimp only [neg, substForm] at hi
      rw [substForm_var_self] at hi
      have hstep : ClassProv Γ (.imp φ (neg (.all x (neg (negTrans φ))))) :=
        class_comp (class_iff_mpr ih)
          (ClassProv.mp (intProv_to_classProv (int_curry (int_curry (IntProv.mp
            (IntProv.mp (IntProv.s _ (negTrans φ) .bot)
              (IntProv.mp (IntProv.mp (IntProv.s _ (.all x (neg (negTrans φ))) (neg (negTrans φ)))
                (int_comp (IntProv.andLeft _ _) (IntProv.andLeft _ _)))
                (IntProv.andRight _ _)))
            (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))))) hi)
      exact ClassProv.exElim hfr hstep
    exact class_iff_intro hmp hmpr

private theorem class_cut_axioms {Γ Δ : Form → Prop} {φ : Form}
    (hΓ : ∀ ψ, Γ ψ → ClassProv Δ ψ) (h : ClassProv Γ φ) : ClassProv Δ φ := by
  induction h with
  | ax hγ => exact hΓ _ hγ
  | k φ ψ => exact ClassProv.k φ ψ
  | s φ ψ χ => exact ClassProv.s φ ψ χ
  | andIntro φ ψ => exact ClassProv.andIntro φ ψ
  | andLeft φ ψ => exact ClassProv.andLeft φ ψ
  | andRight φ ψ => exact ClassProv.andRight φ ψ
  | orLeft φ ψ => exact ClassProv.orLeft φ ψ
  | orRight φ ψ => exact ClassProv.orRight φ ψ
  | orElim φ ψ χ => exact ClassProv.orElim φ ψ χ
  | exFalso φ => exact ClassProv.exFalso φ
  | dne φ => exact ClassProv.dne φ
  | allInst x t φ hf => exact ClassProv.allInst x t φ hf
  | allGen hfr _ ih => exact ClassProv.allGen hfr ih
  | exIntro x t φ hf => exact ClassProv.exIntro x t φ hf
  | exElim hfr _ ih => exact ClassProv.exElim hfr ih
  | mp _ _ ih1 ih2 => exact ClassProv.mp ih1 ih2

private theorem classProv_iff_intProv_negTrans (Γ : Form → Prop) (φ : Form) :
    ClassProv Γ φ ↔ IntProv (fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ) (negTrans φ) := by
  constructor
  · exact classProv_to_intProv_negTrans
  · intro hint
    have hcl : ClassProv (fun ψ => ∃ γ, Γ γ ∧ ψ = negTrans γ) (negTrans φ) :=
      intProv_to_classProv hint
    have hclΓ : ClassProv Γ (negTrans φ) :=
      class_cut_axioms (fun _ ⟨γ, hγ, hEq⟩ =>
        hEq ▸ ClassProv.mp (class_iff_mpr (classProv_negTrans_iff γ)) (ClassProv.ax hγ)) hcl
    exact ClassProv.mp (class_iff_mp (classProv_negTrans_iff φ)) hclΓ

/-! ### Section 5: Part 3 — `Δ₀`-LEM Bridge and Conditional Collapse Equivalence -/

private theorem int_and_congr {Γ : Form → Prop} {φ1 φ2 ψ1 ψ2 : Form}
    (h1 : IntProv Γ (iffForm φ1 φ2)) (h2 : IntProv Γ (iffForm ψ1 ψ2)) :
    IntProv Γ (iffForm (.and φ1 ψ1) (.and φ2 ψ2)) := by
  have mk : ∀ {a1 a2 b1 b2 : Form},
      IntProv Γ (.imp a1 a2) → IntProv Γ (.imp b1 b2) →
      IntProv Γ (.imp (.and a1 b1) (.and a2 b2)) := fun {a1 a2 b1 b2} ha hb =>
    IntProv.mp (IntProv.mp (IntProv.s _ b2 (.and a2 b2))
      (int_comp (int_comp (IntProv.andLeft a1 b1) ha) (IntProv.andIntro a2 b2)))
      (int_comp (IntProv.andRight a1 b1) hb)
  exact int_iff_intro (mk (int_iff_mp h1) (int_iff_mp h2))
    (mk (int_iff_mpr h1) (int_iff_mpr h2))

private theorem int_imp_congr {Γ : Form → Prop} {φ1 φ2 ψ1 ψ2 : Form}
    (h1 : IntProv Γ (iffForm φ1 φ2)) (h2 : IntProv Γ (iffForm ψ1 ψ2)) :
    IntProv Γ (iffForm (.imp φ1 ψ1) (.imp φ2 ψ2)) := by
  have mk : ∀ {a1 a2 b1 b2 : Form},
      IntProv Γ (.imp a2 a1) → IntProv Γ (.imp b1 b2) →
      IntProv Γ (.imp (.imp a1 b1) (.imp a2 b2)) := fun {a1 a2 b1 b2} ha hb =>
    IntProv.mp (IntProv.mp
      (int_curry (int_curry (int_curry (IntProv.mp
        (IntProv.mp (IntProv.s _ b1 b2)
          (int_comp (IntProv.andLeft _ _) (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _))))
        (IntProv.mp
          (IntProv.mp (IntProv.s _ a1 b1) (int_comp (IntProv.andLeft _ _) (IntProv.andRight _ _)))
          (IntProv.mp
            (IntProv.mp (IntProv.s _ a2 a1)
              (int_comp (IntProv.andLeft _ _) (int_comp (IntProv.andLeft _ _) (IntProv.andLeft _ _))))
            (IntProv.andRight _ _)))))))
      ha) hb
  exact int_iff_intro (mk (int_iff_mpr h1) (int_iff_mp h2))
    (mk (int_iff_mp h1) (int_iff_mpr h2))

private theorem int_all_congr {Γ : Form → Prop} (x : Nat) {φ ψ : Form}
    (h : IntProv Γ (iffForm φ ψ)) : IntProv Γ (iffForm (.all x φ) (.all x ψ)) :=
  int_iff_intro (int_all_mono x (int_iff_mp h)) (int_all_mono x (int_iff_mpr h))

private theorem int_delta0_negTrans_iff {T : Form → Prop}
    (hlem : ∀ θ, IsDelta0 θ → IntProv T (.or θ (neg θ))) :
    ∀ {θ : Form}, IsDelta0 θ → IntProv T (iffForm (negTrans θ) θ) := by
  intro θ hθ
  induction hθ with
  | eq t1 t2 =>
    exact int_iff_intro (int_dne_of_lem (hlem _ (IsDelta0.eq t1 t2))) (int_dni _)
  | lt t1 t2 =>
    exact int_iff_intro (int_dne_of_lem (hlem _ (IsDelta0.lt t1 t2))) (int_dni _)
  | bot => exact int_iff_intro (int_id .bot) (int_id .bot)
  | and _ _ ih1 ih2 => exact int_and_congr ih1 ih2
  | @or φ ψ h1 h2 ih1 ih2 =>
    have hlemOr := hlem _ (IsDelta0.or h1 h2)
    have hmp : IntProv T (.imp (neg (.and (neg (negTrans φ)) (neg (negTrans ψ)))) (.or φ ψ)) := by
      have hcontra : IntProv T (.imp (neg (.or φ ψ)) (.and (neg (negTrans φ)) (neg (negTrans ψ)))) :=
        IntProv.mp
          (IntProv.mp (IntProv.s _ (neg (negTrans ψ)) _)
            (int_comp (int_comp (int_contrapose (IntProv.orLeft φ ψ))
              (int_contrapose (int_iff_mp ih1))) (IntProv.andIntro _ _)))
          (int_comp (int_contrapose (IntProv.orRight φ ψ)) (int_contrapose (int_iff_mp ih2)))
      exact int_comp (int_contrapose hcontra) (int_dne_of_lem hlemOr)
    have hmpr : IntProv T (.imp (.or φ ψ) (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) := by
      have hl : IntProv T (.imp φ (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) :=
        int_comp (int_iff_mpr ih1)
          (int_curry (IntProv.mp
            (IntProv.mp (IntProv.s _ (negTrans φ) .bot)
              (int_comp (IntProv.andRight (negTrans φ) (.and (neg (negTrans φ)) (neg (negTrans ψ))))
                (IntProv.andLeft (neg (negTrans φ)) (neg (negTrans ψ)))))
            (IntProv.andLeft (negTrans φ) (.and (neg (negTrans φ)) (neg (negTrans ψ))))))
      have hr : IntProv T (.imp ψ (neg (.and (neg (negTrans φ)) (neg (negTrans ψ))))) :=
        int_comp (int_iff_mpr ih2)
          (int_curry (IntProv.mp
            (IntProv.mp (IntProv.s _ (negTrans ψ) .bot)
              (int_comp (IntProv.andRight (negTrans ψ) (.and (neg (negTrans φ)) (neg (negTrans ψ))))
                (IntProv.andRight (neg (negTrans φ)) (neg (negTrans ψ)))))
            (IntProv.andLeft (negTrans ψ) (.and (neg (negTrans φ)) (neg (negTrans ψ))))))
      exact IntProv.mp (IntProv.mp (IntProv.orElim φ ψ _) hl) hr
    exact int_iff_intro hmp hmpr
  | imp _ _ ih1 ih2 => exact int_imp_congr ih1 ih2
  | @bAll x t _ _ _ ih =>
    have hlt := int_iff_intro (int_dne_of_lem (hlem _ (IsDelta0.lt (.var x) t))) (int_dni _)
    exact int_all_congr x (int_imp_congr hlt ih)
  | @bEx x t φ hvt hφ ih =>
    have hlemEx := hlem _ (IsDelta0.bEx hvt hφ)
    have hlt := int_iff_intro (int_dne_of_lem (hlem _ (IsDelta0.lt (.var x) t))) (int_dni _)
    have hbody := int_and_congr hlt ih
    let B := Form.and (.lt (.var x) t) φ
    have hmp : IntProv T (.imp (neg (.all x (neg (negTrans B)))) (.ex x B)) := by
      have h1 : IntProv T (.imp (neg (.ex x B)) (.all x (neg (negTrans B)))) := by
        have hfr : freeIn x (neg (.ex x B)) = false := by
          dsimp only [neg, freeIn]; rw [if_pos rfl]; rfl
        have hex := IntProv.exIntro (Γ := T) x (.var x) B (freeFor_var_self x B)
        rw [substForm_var_self] at hex
        exact IntProv.allGen hfr (int_comp (int_contrapose hex) (int_contrapose (int_iff_mp hbody)))
      exact int_comp (int_contrapose h1) (int_dne_of_lem hlemEx)
    have hmpr : IntProv T (.imp (.ex x B) (neg (.all x (neg (negTrans B))))) := by
      have hfr : freeIn x (neg (.all x (neg (negTrans B)))) = false := by
        dsimp only [neg, freeIn]; rw [if_pos rfl]; rfl
      have hi := IntProv.allInst (Γ := T) x (.var x) (neg (negTrans B))
        (by dsimp only [neg, freeFor]; rw [Bool.and_true]; exact freeFor_var_self x (negTrans B))
      dsimp only [neg, substForm] at hi
      rw [substForm_var_self] at hi
      have hstep : IntProv T (.imp B (neg (.all x (neg (negTrans B))))) :=
        int_comp (int_iff_mpr hbody)
          (int_curry (IntProv.mp
            (IntProv.mp (IntProv.s (.and (negTrans B) (.all x (neg (negTrans B)))) (negTrans B) .bot)
              (int_comp (IntProv.andRight (negTrans B) (.all x (neg (negTrans B)))) hi))
            (IntProv.andLeft (negTrans B) (.all x (neg (negTrans B))))))
      exact IntProv.exElim hfr hstep
    exact int_iff_intro hmp hmpr

private theorem varInTerm_substTerm_false {y x : Nat} {s t : Term}
    (hs : varInTerm y s = false) (ht : varInTerm y t = false) :
    varInTerm y (substTerm x s t) = false := by
  induction t with
  | var z =>
    dsimp only [substTerm]
    by_cases h : z = x
    · rw [if_pos h]; exact hs
    · rw [if_neg h]; exact ht
  | zero => rfl
  | succ t ih => exact ih ht
  | add t1 t2 ih1 ih2 =>
    dsimp only [varInTerm] at ht
    have h1 : varInTerm y t1 = false := by
      cases h : varInTerm y t1
      · rfl
      · rw [h] at ht; exact Bool.noConfusion (ht)
    have h2 : varInTerm y t2 = false := by
      cases h : varInTerm y t2
      · rfl
      · rw [h, Bool.or_true] at ht; exact Bool.noConfusion (ht)
    dsimp only [substTerm, varInTerm]
    rw [ih1 h1, ih2 h2]; rfl
  | mul t1 t2 ih1 ih2 =>
    dsimp only [varInTerm] at ht
    have h1 : varInTerm y t1 = false := by
      cases h : varInTerm y t1
      · rfl
      · rw [h] at ht; exact Bool.noConfusion (ht)
    have h2 : varInTerm y t2 = false := by
      cases h : varInTerm y t2
      · rfl
      · rw [h, Bool.or_true] at ht; exact Bool.noConfusion (ht)
    dsimp only [substTerm, varInTerm]
    rw [ih1 h1, ih2 h2]; rfl

private theorem isDelta0_substForm (x : Nat) (s : Term)
    (hs : ∀ y, y ≠ x → varInTerm y s = false) :
    ∀ {θ : Form}, IsDelta0 θ → IsDelta0 (substForm x s θ) := by
  intro θ hθ
  induction hθ with
  | eq t1 t2 => exact IsDelta0.eq _ _
  | lt t1 t2 => exact IsDelta0.lt _ _
  | bot => exact IsDelta0.bot
  | and _ _ ih1 ih2 => exact IsDelta0.and ih1 ih2
  | or _ _ ih1 ih2 => exact IsDelta0.or ih1 ih2
  | imp _ _ ih1 ih2 => exact IsDelta0.imp ih1 ih2
  | @bAll y t φ hvt hφ ih =>
    dsimp only [substForm]
    by_cases hyx : y = x
    · rw [if_pos hyx]; exact IsDelta0.bAll hvt hφ
    · rw [if_neg hyx]
      dsimp only [substForm, substTerm]
      rw [if_neg hyx]
      exact IsDelta0.bAll (varInTerm_substTerm_false (hs y hyx) hvt) ih
  | @bEx y t φ hvt hφ ih =>
    dsimp only [substForm]
    by_cases hyx : y = x
    · rw [if_pos hyx]; exact IsDelta0.bEx hvt hφ
    · rw [if_neg hyx]
      dsimp only [substForm, substTerm]
      rw [if_neg hyx]
      exact IsDelta0.bEx (varInTerm_substTerm_false (hs y hyx) hvt) ih

private theorem int_delta0_indAxiom_negTrans_iff {T : Form → Prop}
    (hlem : ∀ θ, IsDelta0 θ → IntProv T (.or θ (neg θ)))
    (x : Nat) (θ : Form) (hθ : IsDelta0 θ) :
    IntProv T (iffForm (negTrans (indAxiom x θ)) (indAxiom x θ)) := by
  have h0 : IsDelta0 (substForm x .zero θ) :=
    isDelta0_substForm x .zero (fun _ _ => rfl) hθ
  have hS : IsDelta0 (substForm x (.succ (.var x)) θ) :=
    isDelta0_substForm x (.succ (.var x)) (fun y hy => by
      dsimp only [varInTerm]
      exact decide_eq_false (fun h => hy h.symm)) hθ
  have eθ := int_delta0_negTrans_iff hlem hθ
  have e0 := int_delta0_negTrans_iff hlem h0
  have eS := int_delta0_negTrans_iff hlem hS
  dsimp only [indAxiom, negTrans]
  exact int_imp_congr (int_and_congr e0 (int_all_congr x (int_imp_congr eθ eS)))
    (int_all_congr x eθ)

private theorem conditional_collapse_equiv (A : Nat → Form → Prop)
    (hmono : ∀ m n, m ≤ n → ∀ ψ, A m ψ → A n ψ)
    (hstab : ∃ k : Nat, ∀ ψ, (∃ n, A n ψ) → IntProv (A k) (iffForm (negTrans ψ) ψ)) :
    (∃ i : Nat, ∀ ψ, (∃ n, A n ψ) → ClassProv (A i) ψ) ↔
    (∃ j : Nat, ∀ ψ, (∃ n, A n ψ) → IntProv (A j) ψ) := by
  constructor
  · rintro ⟨i, hi⟩
    rcases hstab with ⟨k, hk⟩
    refine ⟨Nat.max i k, fun ψ hψ => ?_⟩
    have hcl : ClassProv (A i) ψ := hi ψ hψ
    have hintN : IntProv (fun χ => ∃ γ, A i γ ∧ χ = negTrans γ) (negTrans ψ) :=
      classProv_to_intProv_negTrans hcl
    have hleI : i ≤ Nat.max i k := by unfold Nat.max; omega
    have hleK : k ≤ Nat.max i k := by unfold Nat.max; omega
    have hctx : ∀ χ, (∃ γ, A i γ ∧ χ = negTrans γ) → IntProv (A (Nat.max i k)) χ := by
      rintro χ ⟨γ, hγ, rfl⟩
      have heq : IntProv (A (Nat.max i k)) (iffForm (negTrans γ) γ) :=
        int_weaken (hmono k (Nat.max i k) hleK) (hk γ ⟨i, hγ⟩)
      exact IntProv.mp (int_iff_mpr heq) (IntProv.ax (hmono i (Nat.max i k) hleI γ hγ))
    have hN : IntProv (A (Nat.max i k)) (negTrans ψ) := int_cut_axioms hctx hintN
    have heqψ : IntProv (A (Nat.max i k)) (iffForm (negTrans ψ) ψ) :=
      int_weaken (hmono k (Nat.max i k) hleK) (hk ψ hψ)
    exact IntProv.mp (int_iff_mp heqψ) hN
  · rintro ⟨j, hj⟩
    exact ⟨j, fun ψ hψ => intProv_to_classProv (hj ψ hψ)⟩

/-! ### Section 6: Part 4 — Explicit 2-World Kripke Model Separation -/

private def sepKripke (j : Nat) : KripkeModel where
  W := Bool
  le u v := u = false ∨ v = true
  le_refl w := by cases w <;> simp
  le_trans := by
    intro u v w h1 h2
    cases u <;> cases v <;> cases w <;> simp_all
  D := Unit
  zeroVal := ()
  succVal _ := ()
  addVal _ _ := ()
  mulVal _ _ := ()
  eqRel _ _ _ := True
  ltRel _ _ _ := False
  predRel w k _ := w = true ∨ k < j
  eq_mono _ h := h
  lt_mono _ h := h
  pred_mono := by
    intro u v k _ hle hp
    rcases hp with rfl | hlt
    · rcases hle with h | h
      · exact Bool.noConfusion (h)
      · exact Or.inl h
    · exact Or.inr hlt

private theorem part4_kripke_separation :
    (∀ ψ, lemUnion ψ → ClassProv (lemHierarchy 0) ψ) ∧
    (∀ j : Nat, ¬ (∀ ψ, lemUnion ψ → IntProv (lemHierarchy j) ψ)) ∧
    ¬ ((∃ i : Nat, ∀ ψ, lemUnion ψ → ClassProv (lemHierarchy i) ψ) ↔
       (∃ j : Nat, ∀ ψ, lemUnion ψ → IntProv (lemHierarchy j) ψ)) := by
  have hClass0 : ∀ ψ, lemUnion ψ → ClassProv (lemHierarchy 0) ψ := by
    rintro ψ ⟨k, rfl⟩
    exact class_lem (.pred k .zero)
  have hNotInt : ∀ j : Nat, ¬ (∀ ψ, lemUnion ψ → IntProv (lemHierarchy j) ψ) := by
    intro j hj
    have hprov : IntProv (lemHierarchy j) (.or (.pred j .zero) (neg (.pred j .zero))) :=
      hj _ ⟨j, rfl⟩
    have hValid : ∀ γ, lemHierarchy j γ → ∀ w env, Forces (sepKripke j) w env γ := by
      rintro γ ⟨k, hkj, rfl⟩ w env
      exact Or.inl (Or.inr hkj)
    have hF := kripke_sound (sepKripke j) (lemHierarchy j) _ hprov hValid false (fun _ => ())
    rcases hF with hpos | hneg
    · rcases hpos with htrue | hlt
      · exact Bool.false_ne_true htrue
      · exact Nat.lt_irrefl j hlt
    · exact hneg true (Or.inr rfl) (Or.inl rfl)
  refine ⟨hClass0, hNotInt, ?_⟩
  intro hiff
  rcases hiff.mp ⟨0, hClass0⟩ with ⟨j, hj⟩
  exact hNotInt j hj

/-! ### Section 7: Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_265087.main :=
  ⟨⟨fun _ _ h => intProv_to_classProv h,
    kripke_sound,
    fun _ ⟨j, hj⟩ => ⟨j, fun ψ hψ => intProv_to_classProv (hj ψ hψ)⟩⟩,
   ⟨fun _ φ => int_negTrans_dne φ,
    fun _ φ => classProv_negTrans_iff φ,
    classProv_iff_intProv_negTrans⟩,
   ⟨fun _ hlem => ⟨fun _ hθ => int_delta0_negTrans_iff hlem hθ,
      fun x θ hθ _ _ => int_delta0_indAxiom_negTrans_iff hlem x θ hθ⟩,
    conditional_collapse_equiv⟩,
   part4_kripke_separation⟩
