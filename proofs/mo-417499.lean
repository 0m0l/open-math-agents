import OMAStatements.S_mo_417499
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Ring

namespace MO417499

open OMA.S_mo_417499

/-! ### Derived connectives, first-order semantics of `PA`, and soundness -/

def fOr (φ ψ : Formula) : Formula := φ.neg.imp ψ
def fEx (x : ℕ) (φ : Formula) : Formula := (Formula.all x φ.neg).neg

/-- A first-order structure for `{0, S, +, *}`. -/
class ArithStruct (M : Type) extends Zero M, One M, Add M, Mul M where

def aSucc {M : Type} [ArithStruct M] (a : M) : M := a + 1

def evalT {M : Type} [ArithStruct M] (env : ℕ → M) : Term → M
  | .var x => env x
  | .zero => 0
  | .succ t => evalT env t + 1
  | .add t₁ t₂ => evalT env t₁ + evalT env t₂
  | .mul t₁ t₂ => evalT env t₁ * evalT env t₂

def Holds {M : Type} [ArithStruct M] (env : ℕ → M) : Formula → Prop
  | .bot => False
  | .eq t₁ t₂ => evalT env t₁ = evalT env t₂
  | .imp φ ψ => Holds env φ → Holds env ψ
  | .all x φ => ∀ a : M, Holds (Function.update env x a) φ

@[simp] lemma Holds_neg {M : Type} [ArithStruct M] (env : ℕ → M) (φ : Formula) :
    Holds env φ.neg ↔ ¬ Holds env φ := Iff.rfl

@[simp] lemma Holds_and {M : Type} [ArithStruct M] (env : ℕ → M) (φ ψ : Formula) :
    Holds env (φ.and ψ) ↔ Holds env φ ∧ Holds env ψ := by
  simp only [Formula.and, Formula.neg, Holds]
  exact ⟨fun h => ⟨Classical.byContradiction fun h1 => h fun a _ => h1 a,
    Classical.byContradiction fun h2 => h fun _ b => h2 b⟩, fun ⟨a, b⟩ h => h a b⟩

@[simp] lemma Holds_or {M : Type} [ArithStruct M] (env : ℕ → M) (φ ψ : Formula) :
    Holds env (fOr φ ψ) ↔ Holds env φ ∨ Holds env ψ := by
  simp only [fOr, Formula.neg, Holds]
  exact ⟨fun h => (Classical.em _).imp_right h, fun h hn => h.elim (fun a => (hn a).elim) id⟩

@[simp] lemma Holds_iff {M : Type} [ArithStruct M] (env : ℕ → M) (φ ψ : Formula) :
    Holds env (φ.iff ψ) ↔ (Holds env φ ↔ Holds env ψ) := by
  simp only [Formula.iff, Holds_and, Holds]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.mp, h.mpr⟩⟩

@[simp] lemma Holds_ex {M : Type} [ArithStruct M] (env : ℕ → M) (x : ℕ) (φ : Formula) :
    Holds env (fEx x φ) ↔ ∃ a : M, Holds (Function.update env x a) φ := by
  simp only [fEx, Formula.neg, Holds]
  exact ⟨fun h => Classical.byContradiction fun hn => h fun a ha => hn ⟨a, ha⟩,
    fun ⟨a, ha⟩ h => h a ha⟩

@[simp] lemma numeral_vars (n : ℕ) : (numeral n).vars = ∅ := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

lemma evalT_congr {M : Type} [ArithStruct M] {e₁ e₂ : ℕ → M} {t : Term}
    (h : ∀ x ∈ t.vars, e₁ x = e₂ x) : evalT e₁ t = evalT e₂ t := by
  induction t with
  | var x => exact h x (Finset.mem_singleton_self x)
  | zero => rfl
  | succ _ ih => exact congrArg (· + 1) (ih h)
  | add _ _ i1 i2 =>
    exact congrArg₂ (· + ·) (i1 fun x hx => h x (Finset.mem_union_left _ hx))
      (i2 fun x hx => h x (Finset.mem_union_right _ hx))
  | mul _ _ i1 i2 =>
    exact congrArg₂ (· * ·) (i1 fun x hx => h x (Finset.mem_union_left _ hx))
      (i2 fun x hx => h x (Finset.mem_union_right _ hx))

lemma Holds_congr {M : Type} [ArithStruct M] {e₁ e₂ : ℕ → M} {φ : Formula}
    (h : ∀ x ∈ φ.freeVars, e₁ x = e₂ x) : Holds e₁ φ ↔ Holds e₂ φ := by
  induction φ generalizing e₁ e₂ with
  | bot => exact Iff.rfl
  | eq t₁ t₂ =>
    simp only [Holds,
      evalT_congr (t := t₁) (fun x hx => h x (Finset.mem_union_left _ hx)),
      evalT_congr (t := t₂) (fun x hx => h x (Finset.mem_union_right _ hx))]
  | imp _ _ i1 i2 =>
    exact imp_congr (i1 fun x hx => h x (Finset.mem_union_left _ hx))
      (i2 fun x hx => h x (Finset.mem_union_right _ hx))
  | all y _ ih =>
    refine forall_congr' fun a => ih fun x hx => ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [Function.update_of_ne hxy]; exact h x (Finset.mem_erase.mpr ⟨hxy, hx⟩)

lemma term_subst_not_mem {t : Term} {x : ℕ} (hx : x ∉ t.vars) (u : Term) :
    t.subst x u = t := by
  induction t with
  | var y =>
    have : y ≠ x := fun h => hx (h ▸ Finset.mem_singleton_self y)
    simp [Term.subst, this]
  | zero => rfl
  | succ _ ih => exact congrArg Term.succ (ih hx)
  | add _ _ i1 i2 =>
    simp only [Term.vars, Finset.mem_union, not_or] at hx
    exact congrArg₂ Term.add (i1 hx.1) (i2 hx.2)
  | mul _ _ i1 i2 =>
    simp only [Term.vars, Finset.mem_union, not_or] at hx
    exact congrArg₂ Term.mul (i1 hx.1) (i2 hx.2)

lemma subst_not_free {φ : Formula} {x : ℕ} (hx : x ∉ φ.freeVars) (u : Term) :
    φ.subst x u = φ := by
  induction φ with
  | bot => rfl
  | eq _ _ =>
    simp only [Formula.freeVars, Finset.mem_union, not_or] at hx
    exact congrArg₂ Formula.eq (term_subst_not_mem hx.1 u) (term_subst_not_mem hx.2 u)
  | imp _ _ i1 i2 =>
    simp only [Formula.freeVars, Finset.mem_union, not_or] at hx
    exact congrArg₂ Formula.imp (i1 hx.1) (i2 hx.2)
  | all y _ ih =>
    by_cases h : y = x
    · simp [Formula.subst, h]
    · simp [Formula.subst, h, ih fun m => hx (Finset.mem_erase.mpr ⟨Ne.symm h, m⟩)]

lemma evalT_subst {M : Type} [ArithStruct M] (env : ℕ → M) (t : Term) (x : ℕ) (u : Term) :
    evalT env (t.subst x u) = evalT (Function.update env x (evalT env u)) t := by
  induction t with
  | var y => by_cases h : y = x <;> simp [Term.subst, evalT, h]
  | zero => rfl
  | succ _ ih => simp [Term.subst, evalT, ih]
  | add _ _ i1 i2 => simp [Term.subst, evalT, i1, i2]
  | mul _ _ i1 i2 => simp [Term.subst, evalT, i1, i2]

lemma substitutable_of_closed (φ : Formula) (x : ℕ) {u : Term} (hu : u.vars = ∅) :
    φ.Substitutable x u := by
  induction φ with
  | bot | eq _ _ => trivial
  | imp _ _ i1 i2 => exact ⟨i1, i2⟩
  | all _ _ ih => exact Or.inr (Or.inr ⟨by simp [hu], ih⟩)

lemma substitutable_succ_self (φ : Formula) (x : ℕ) : φ.Substitutable x (.succ (.var x)) := by
  induction φ with
  | bot | eq _ _ => trivial
  | imp _ _ i1 i2 => exact ⟨i1, i2⟩
  | all y _ ih =>
    exact if h : y = x then Or.inl h else Or.inr (Or.inr ⟨by simp [Term.vars, h], ih⟩)

@[simp] lemma term_subst_self (t : Term) (x : ℕ) : t.subst x (.var x) = t := by
  induction t with
  | var y => by_cases h : y = x <;> simp [Term.subst, h]
  | zero => rfl
  | succ _ ih => simp [Term.subst, ih]
  | add _ _ i1 i2 => simp [Term.subst, i1, i2]
  | mul _ _ i1 i2 => simp [Term.subst, i1, i2]

@[simp] lemma formula_subst_self (φ : Formula) (x : ℕ) : φ.subst x (.var x) = φ := by
  induction φ with
  | bot => rfl
  | eq _ _ => simp [Formula.subst]
  | imp _ _ i1 i2 => simp [Formula.subst, i1, i2]
  | all y _ ih => by_cases h : y = x <;> simp [Formula.subst, h, ih]

lemma Holds_subst {M : Type} [ArithStruct M] (env : ℕ → M) {φ : Formula} {x : ℕ} {u : Term}
    (hs : φ.Substitutable x u) :
    Holds env (φ.subst x u) ↔ Holds (Function.update env x (evalT env u)) φ := by
  induction φ generalizing env with
  | bot => exact Iff.rfl
  | eq _ _ => simp [Formula.subst, Holds, evalT_subst]
  | imp _ _ i1 i2 => exact imp_congr (i1 env hs.1) (i2 env hs.2)
  | all y ψ ih =>
    by_cases hyx : y = x
    · subst hyx; simp [Formula.subst, Holds, Function.update_idem]
    · rcases hs with h | hnf | ⟨hy, hψ⟩
      · exact absurd h hyx
      · rw [subst_not_free (by simp [Formula.freeVars, hnf])]
        refine forall_congr' fun a => Holds_congr fun z hz => ?_
        by_cases hzy : z = y
        · subst hzy; simp
        · have hzx : z ≠ x := fun h => hnf (h ▸ hz)
          simp [hzy, hzx]
      · simp only [Formula.subst, hyx, ↓reduceIte, Holds]
        refine forall_congr' fun a => (ih (Function.update env y a) hψ).trans ?_
        have hu : evalT (Function.update env y a) u = evalT env u :=
          evalT_congr fun z hz =>
            Function.update_of_ne (fun h : z = y => hy (h ▸ hz)) a env
        rw [hu, Function.update_comm hyx]

/-- A first-order model of Peano arithmetic `PA`. -/
class PAModel (M : Type) extends ArithStruct M where
  succ_ne_zero : ∀ a : M, a + 1 ≠ 0
  succ_inj : ∀ {a b : M}, a + 1 = b + 1 → a = b
  add_zero' : ∀ a : M, a + 0 = a
  add_succ' : ∀ a b : M, a + (b + 1) = (a + b) + 1
  mul_zero' : ∀ a : M, a * 0 = 0
  mul_succ' : ∀ a b : M, a * (b + 1) = a * b + a
  ind_schema : ∀ (x : ℕ) (φ : Formula) (env : ℕ → M),
    Holds env (φ.subst x .zero) →
    (∀ a : M, Holds (Function.update env x a) φ → Holds (Function.update env x (a + 1)) φ) →
    ∀ a : M, Holds (Function.update env x a) φ

instance : ArithStruct ℕ := {}

instance instPAModelNat : PAModel ℕ where
  succ_ne_zero _ := Nat.succ_ne_zero _
  succ_inj h := Nat.succ.inj h
  add_zero' := Nat.add_zero
  add_succ' := Nat.add_succ
  mul_zero' := Nat.mul_zero
  mul_succ' := Nat.mul_succ
  ind_schema x φ env h0 hs a := by
    have h0' : Holds (Function.update env x 0) φ :=
      (Holds_subst env (substitutable_of_closed φ x (u := .zero) rfl)).mp h0
    induction a with
    | zero => exact h0'
    | succ k ih => exact hs k ih

@[simp] lemma evalT_nat_numeral (env : ℕ → ℕ) (n : ℕ) : evalT env (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [numeral, evalT, ih]

/-- Soundness of `PAProves` in every first-order `PAModel` (in particular `ℕ`). -/
theorem pa_sound_model {M : Type} [PAModel M] {φ : Formula} (h : PAProves φ) (env : ℕ → M) :
    Holds env φ := by
  induction h generalizing env with
  | propK _ _ => intro a _; exact a
  | propS _ _ _ => intro a b c; exact a c (b c)
  | dne _ => intro h; exact Classical.not_not.mp h
  | allElim _ _ t hs => intro h; exact (Holds_subst env hs).mpr (h (evalT env t))
  | allImp _ _ _ => intro a b v; exact a v (b v)
  | allIntro x _ hnf =>
    intro h v
    exact (Holds_congr fun z hz =>
      Function.update_of_ne (fun e : z = x => hnf (e ▸ hz)) v env).mpr h
  | eqRefl _ => rfl
  | eqSubst _ _ _ _ s1 s2 =>
    intro he h1
    rw [Holds_subst env s2]; rw [Holds_subst env s1] at h1; rwa [← he]
  | succNeZero => intro a; exact PAModel.succ_ne_zero a
  | succInj => intro a b h; exact PAModel.succ_inj h
  | addZero => intro a; exact PAModel.add_zero' a
  | addSucc => intro a b; exact PAModel.add_succ' a b
  | mulZero => intro a; exact PAModel.mul_zero' a
  | mulSucc => intro a b; exact PAModel.mul_succ' a b
  | induction x ψ =>
    intro h0 hs a
    refine PAModel.ind_schema x ψ env h0 (fun b hb => ?_) a
    have h1 := (Holds_subst (Function.update env x b) (substitutable_succ_self ψ x)).mp (hs b hb)
    simpa [evalT] using h1
  | mp _ _ i1 i2 => exact i1 env (i2 env)
  | gen _ _ ih => intro a; exact ih (Function.update env _ a)

/-! ### Gödel's completeness theorem for first-order `PA` (Henkin construction) -/

lemma term_code_injective : Function.Injective Term.code := by
  intro t₁; induction t₁ with
  | var _ => intro t₂ h; cases t₂ <;> simp [Term.code, Nat.pair_eq_pair] at h; exact congrArg _ h
  | zero => intro t₂ h; cases t₂ <;> simp [Term.code, Nat.pair_eq_pair] at h; rfl
  | succ _ ih =>
    intro t₂ h; cases t₂ <;> simp [Term.code, Nat.pair_eq_pair] at h; exact congrArg _ (ih h)
  | add _ _ i1 i2 =>
    intro t₂ h; cases t₂ <;> simp [Term.code, Nat.pair_eq_pair] at h
    exact congrArg₂ _ (i1 h.1) (i2 h.2)
  | mul _ _ i1 i2 =>
    intro t₂ h; cases t₂ <;> simp [Term.code, Nat.pair_eq_pair] at h
    exact congrArg₂ _ (i1 h.1) (i2 h.2)

lemma formula_code_injective : Function.Injective Formula.code := by
  intro φ₁; induction φ₁ with
  | bot => intro φ₂ h; cases φ₂ <;> simp [Formula.code, Nat.pair_eq_pair] at h; rfl
  | eq _ _ =>
    intro φ₂ h; cases φ₂ <;> simp [Formula.code, Nat.pair_eq_pair] at h
    exact congrArg₂ _ (term_code_injective h.1) (term_code_injective h.2)
  | imp _ _ i1 i2 =>
    intro φ₂ h; cases φ₂ <;> simp [Formula.code, Nat.pair_eq_pair] at h
    exact congrArg₂ _ (i1 h.1) (i2 h.2)
  | all _ _ ih =>
    intro φ₂ h; cases φ₂ <;> simp [Formula.code, Nat.pair_eq_pair] at h
    exact congrArg₂ _ h.1 (ih h.2)

lemma pa_id (φ : Formula) : PAProves (φ.imp φ) :=
  .mp (.mp (.propS φ (φ.imp φ) φ) (.propK φ (φ.imp φ))) (.propK φ φ)

def Ctx (Γ : List Formula) (φ : Formula) : Prop :=
  PAProves (Γ.foldl (fun r θ => θ.imp r) φ)

lemma ctx_of_pa : ∀ {Γ : List Formula} {φ : Formula}, PAProves φ → Ctx Γ φ
  | [], _, h => h
  | θ :: Γ, _, h => ctx_of_pa (Γ := Γ) (.mp (.propK _ θ) h)

lemma ctx_mp : ∀ {Γ : List Formula} {φ ψ : Formula},
    Ctx Γ (φ.imp ψ) → Ctx Γ φ → Ctx Γ ψ
  | [], _, _, h₁, h₂ => .mp h₁ h₂
  | θ :: Γ, φ, ψ, h₁, h₂ =>
    ctx_mp (Γ := Γ) (ctx_mp (Γ := Γ) (ctx_of_pa (.propS θ φ ψ)) h₁) h₂

lemma ctx_wk {Γ : List Formula} {φ : Formula} (ψ : Formula) (h : Ctx Γ φ) : Ctx (ψ :: Γ) φ :=
  ctx_mp (Γ := Γ) (ctx_of_pa (.propK φ ψ)) h

lemma ctx_hyp : ∀ {Γ : List Formula} {φ : Formula}, φ ∈ Γ → Ctx Γ φ
  | [], _, h => nomatch h
  | ψ :: Γ, _, h =>
    (List.mem_cons.mp h).elim (fun e => e ▸ (ctx_of_pa (Γ := Γ) (pa_id ψ) : Ctx (ψ :: Γ) ψ))
      (fun m => ctx_wk ψ (ctx_hyp m))

lemma ctx_mono {Γ Δ : List Formula} {φ : Formula} (hs : ∀ θ ∈ Γ, θ ∈ Δ) (h : Ctx Γ φ) :
    Ctx Δ φ := by
  induction Γ generalizing φ with
  | nil => exact ctx_of_pa h
  | cons ψ Γ ih =>
    exact ctx_mp (ih (fun θ m => hs θ (List.mem_cons_of_mem ψ m)) h)
      (ctx_hyp (hs ψ List.mem_cons_self))

lemma ctx_byContra {Γ : List Formula} {φ : Formula} (h : Ctx (φ.neg :: Γ) .bot) : Ctx Γ φ :=
  ctx_mp (ctx_of_pa (.dne φ)) h

lemma ctx_exfalso {Γ : List Formula} {φ : Formula} (h : Ctx Γ .bot) : Ctx Γ φ :=
  ctx_byContra (ctx_wk φ.neg h)

lemma ctx_allI {Γ : List Formula} {x : ℕ} : ∀ {φ : Formula},
    (∀ θ ∈ Γ, x ∉ θ.freeVars) → Ctx Γ φ → Ctx Γ (.all x φ) := by
  induction Γ with
  | nil => intro _ _ h; exact .gen x h
  | cons θ Γ ih =>
    intro φ hx h
    have h2 := ctx_mp (ctx_of_pa (.allImp x θ φ))
      (ih (fun ψ m => hx ψ (List.mem_cons_of_mem θ m)) h)
    exact ctx_mp (ctx_wk θ h2)
      (ctx_mp (ctx_of_pa (.allIntro x θ (hx θ List.mem_cons_self)))
        (ctx_hyp List.mem_cons_self))

def tMaxVar : Term → ℕ
  | .var x => x + 1
  | .zero => 0
  | .succ t => tMaxVar t
  | .add a b => max (tMaxVar a) (tMaxVar b)
  | .mul a b => max (tMaxVar a) (tMaxVar b)

def fMaxVar : Formula → ℕ
  | .bot => 0
  | .eq a b => max (tMaxVar a) (tMaxVar b)
  | .imp a b => max (fMaxVar a) (fMaxVar b)
  | .all x a => max (x + 1) (fMaxVar a)

lemma not_mem_vars_of_maxVar_le {t : Term} {c : ℕ} (h : tMaxVar t ≤ c) : c ∉ t.vars := by
  induction t with
  | var x => simp [tMaxVar] at h; simp [Term.vars]; omega
  | zero => simp [Term.vars]
  | succ _ ih => exact ih h
  | add _ _ i1 i2 =>
    simp [tMaxVar] at h; simp [Term.vars, i1 h.1, i2 h.2]
  | mul _ _ i1 i2 =>
    simp [tMaxVar] at h; simp [Term.vars, i1 h.1, i2 h.2]

lemma not_mem_freeVars_of_maxVar_le {φ : Formula} {c : ℕ} (h : fMaxVar φ ≤ c) :
    c ∉ φ.freeVars := by
  induction φ with
  | bot => simp [Formula.freeVars]
  | eq _ _ =>
    simp [fMaxVar] at h
    simp [Formula.freeVars, not_mem_vars_of_maxVar_le h.1, not_mem_vars_of_maxVar_le h.2]
  | imp _ _ i1 i2 =>
    simp [fMaxVar] at h; simp [Formula.freeVars, i1 h.1, i2 h.2]
  | all x _ ih =>
    simp [fMaxVar] at h; simp [Formula.freeVars, ih h.2]

lemma substitutable_of_maxVar_le {φ : Formula} (x : ℕ) {c : ℕ} (h : fMaxVar φ ≤ c) :
    φ.Substitutable x (.var c) := by
  induction φ with
  | bot | eq _ _ => trivial
  | imp _ _ i1 i2 => simp [fMaxVar] at h; exact ⟨i1 h.1, i2 h.2⟩
  | all y _ ih =>
    simp [fMaxVar] at h
    exact Or.inr (Or.inr ⟨by simp [Term.vars]; omega, ih h.2⟩)

lemma subst_var_cancel {φ : Formula} {x c : ℕ} (h : fMaxVar φ ≤ c) :
    (φ.subst x (.var c)).subst c (.var x) = φ := by
  have hterm : ∀ t : Term, tMaxVar t ≤ c → (t.subst x (.var c)).subst c (.var x) = t := by
    intro t ht; induction t with
    | var y =>
      simp [tMaxVar] at ht
      by_cases hy : y = x
      · subst hy; simp [Term.subst]
      · have : y ≠ c := by omega
        simp [Term.subst, hy, this]
    | zero => rfl
    | succ _ ih => exact congrArg Term.succ (ih ht)
    | add _ _ i1 i2 =>
      simp [tMaxVar] at ht; exact congrArg₂ Term.add (i1 ht.1) (i2 ht.2)
    | mul _ _ i1 i2 =>
      simp [tMaxVar] at ht; exact congrArg₂ Term.mul (i1 ht.1) (i2 ht.2)
  induction φ with
  | bot => rfl
  | eq _ _ =>
    simp [fMaxVar] at h; exact congrArg₂ Formula.eq (hterm _ h.1) (hterm _ h.2)
  | imp _ _ i1 i2 =>
    simp [fMaxVar] at h; exact congrArg₂ Formula.imp (i1 h.1) (i2 h.2)
  | all y ψ ih =>
    simp [fMaxVar] at h
    have hyc : y ≠ c := by omega
    by_cases hyx : y = x
    · subst hyx
      simp [Formula.subst, hyc, subst_not_free (not_mem_freeVars_of_maxVar_le h.2)]
    · simp [Formula.subst, hyx, hyc, ih h.2]

lemma subst_var_sub_back {φ : Formula} {x c : ℕ} (h : fMaxVar φ ≤ c) :
    (φ.subst x (.var c)).Substitutable c (.var x) := by
  induction φ with
  | bot | eq _ _ => trivial
  | imp _ _ i1 i2 => simp [fMaxVar] at h; exact ⟨i1 h.1, i2 h.2⟩
  | all y ψ ih =>
    simp [fMaxVar] at h
    by_cases hyx : y = x
    · subst hyx
      simp only [Formula.subst, ↓reduceIte]
      exact Or.inr (Or.inl (not_mem_freeVars_of_maxVar_le h.2))
    · simp only [Formula.subst, hyx, ↓reduceIte]
      exact Or.inr (Or.inr ⟨by simp [Term.vars, hyx], ih h.2⟩)

/-- Parallel substitution of terms for finitely many variables (done via a fresh shift so zero
capture occurs between variables). -/
def list_maxVar : List Formula → ℕ
  | [] => 0
  | φ :: Γ => max (fMaxVar φ) (list_maxVar Γ)

lemma not_free_of_list_maxVar {Γ : List Formula} {c : ℕ} (h : list_maxVar Γ ≤ c) :
    ∀ θ ∈ Γ, c ∉ θ.freeVars := by
  induction Γ with
  | nil => intro _ m; cases m
  | cons φ Γ ih =>
    simp [list_maxVar] at h
    intro θ m
    exact (List.mem_cons.mp m).elim (fun e => e ▸ not_mem_freeVars_of_maxVar_le h.1) (ih h.2 θ)

lemma subst_var_not_free (ψ : Formula) {x c : ℕ} (hxc : x ≠ c) :
    x ∉ (ψ.subst x (.var c)).freeVars := by
  have ht : ∀ t : Term, x ∉ (t.subst x (.var c)).vars := fun t => by
    induction t with
    | var y => by_cases h : y = x <;> simp [Term.subst, Term.vars, h] <;> omega
    | zero => simp [Term.subst, Term.vars]
    | succ _ ih => exact ih
    | add _ _ i1 i2 => simp [Term.subst, Term.vars, i1, i2]
    | mul _ _ i1 i2 => simp [Term.subst, Term.vars, i1, i2]
  induction ψ with
  | bot => simp [Formula.subst, Formula.freeVars]
  | eq a b => simp [Formula.subst, Formula.freeVars, ht a, ht b]
  | imp _ _ i1 i2 => simp [Formula.subst, Formula.freeVars, i1, i2]
  | all y _ ih => by_cases h : y = x <;> simp [Formula.subst, Formula.freeVars, h, ih]

lemma henkin_step_consistent {Γ : List Formula} {x : ℕ} {φ : Formula} {c : ℕ}
    (hcon : ¬ Ctx Γ .bot) (hmem : (Formula.all x φ).neg ∈ Γ)
    (hcΓ : list_maxVar Γ ≤ c) (hcφ : fMaxVar φ ≤ c) :
    ¬ Ctx ((φ.subst x (.var c)).neg :: Γ) .bot := by
  intro hbot
  have hallc : Ctx Γ (.all c (φ.subst x (.var c))) :=
    ctx_allI (not_free_of_list_maxVar hcΓ) (ctx_byContra hbot)
  have himp : PAProves ((Formula.all c (φ.subst x (.var c))).imp (.all x φ)) := by
    refine ctx_allI (Γ := [.all c (φ.subst x (.var c))]) ?_ ?_
    · intro θ m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m
      intro hxf
      rcases Finset.mem_erase.mp hxf with ⟨hxc, hm⟩
      exact subst_var_not_free φ hxc hm
    · have h1 := ctx_mp (ctx_of_pa (.allElim c (φ.subst x (.var c)) (.var x)
        (subst_var_sub_back hcφ))) (ctx_hyp (Γ := [.all c (φ.subst x (.var c))]) List.mem_cons_self)
      rwa [subst_var_cancel hcφ] at h1
  exact hcon (ctx_mp (ctx_hyp hmem) (ctx_mp (ctx_of_pa himp) hallc))

def tInstOdd (σ : ℕ → Term) : Term → Term
  | .var x => σ x
  | .zero => .zero
  | .succ t => .succ (tInstOdd σ t)
  | .add a b => .add (tInstOdd σ a) (tInstOdd σ b)
  | .mul a b => .mul (tInstOdd σ a) (tInstOdd σ b)

def fInstOdd (σ : ℕ → Term) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq (tInstOdd σ a) (tInstOdd σ b)
  | .imp a b => .imp (fInstOdd σ a) (fInstOdd σ b)
  | .all x ψ => .all (2 * x) (fInstOdd (Function.update σ x (.var (2 * x))) ψ)

def IsOddTerm (t : Term) : Prop := ∀ z ∈ t.vars, z % 2 = 1
def OddTerm : Type := {t : Term // IsOddTerm t}

lemma oddTerm_not_even (t : OddTerm) (y : ℕ) : 2 * y ∉ t.1.vars :=
  fun hm => by have := t.2 _ hm; omega

lemma instOdd_sub_odd (φ : Formula) (σ : ℕ → Term) (x : ℕ) (u : OddTerm) :
    (fInstOdd σ φ).Substitutable (2 * x) u.1 := by
  induction φ generalizing σ with
  | bot | eq _ _ => trivial
  | imp _ _ i1 i2 => exact ⟨i1 σ, i2 σ⟩
  | all y _ ih => exact Or.inr (Or.inr ⟨oddTerm_not_even u y, ih _⟩)

lemma term_instOdd_subst (t : Term) (σ : ℕ → Term) (x : ℕ) (u : Term)
    (hσ : ∀ z ∈ t.vars, z ≠ x → 2 * x ∉ (σ z).vars) :
    (tInstOdd (Function.update σ x (.var (2 * x))) t).subst (2 * x) u =
      tInstOdd (Function.update σ x u) t := by
  induction t with
  | var z =>
    by_cases h : z = x
    · subst h; simp [tInstOdd, Term.subst]
    · simp [tInstOdd, h, term_subst_not_mem (hσ z (Finset.mem_singleton_self z) h)]
  | zero => rfl
  | succ _ ih => exact congrArg _ (ih hσ)
  | add _ _ i1 i2 =>
    exact congrArg₂ _ (i1 fun z m => hσ z (Finset.mem_union_left _ m))
      (i2 fun z m => hσ z (Finset.mem_union_right _ m))
  | mul _ _ i1 i2 =>
    exact congrArg₂ _ (i1 fun z m => hσ z (Finset.mem_union_left _ m))
      (i2 fun z m => hσ z (Finset.mem_union_right _ m))

lemma instOdd_subst_eq (φ : Formula) (σ : ℕ → Term) (x : ℕ) (u : Term)
    (hσ : ∀ z ∈ φ.freeVars, z ≠ x → 2 * x ∉ (σ z).vars) :
    (fInstOdd (Function.update σ x (.var (2 * x))) φ).subst (2 * x) u =
      fInstOdd (Function.update σ x u) φ := by
  induction φ generalizing σ with
  | bot => rfl
  | eq a b =>
    exact congrArg₂ Formula.eq
      (term_instOdd_subst a σ x u fun z m => hσ z (Finset.mem_union_left _ m))
      (term_instOdd_subst b σ x u fun z m => hσ z (Finset.mem_union_right _ m))
  | imp _ _ i1 i2 =>
    exact congrArg₂ Formula.imp
      (i1 σ fun z m => hσ z (Finset.mem_union_left _ m))
      (i2 σ fun z m => hσ z (Finset.mem_union_right _ m))
  | all y ψ ih =>
    by_cases h : y = x
    · subst h; simp [fInstOdd, Formula.subst, Function.update_idem]
    · have h2 : 2 * y ≠ 2 * x := by omega
      simp only [fInstOdd, Formula.subst, h2, ↓reduceIte]
      rw [Function.update_comm (Ne.symm h), Function.update_comm (f := σ) (Ne.symm h)]
      refine congrArg (Formula.all (2 * y)) (ih _ fun z hz hzx => ?_)
      by_cases hzy : z = y
      · subst hzy; simp [Term.vars]; omega
      · simp only [Function.update_of_ne hzy]
        exact hσ z (Finset.mem_erase.mpr ⟨hzy, hz⟩) hzx

lemma term_instOdd_congr {σ₁ σ₂ : ℕ → Term} {t : Term} (h : ∀ z ∈ t.vars, σ₁ z = σ₂ z) :
    tInstOdd σ₁ t = tInstOdd σ₂ t := by
  induction t with
  | var z => exact h z (Finset.mem_singleton_self z)
  | zero => rfl
  | succ _ ih => exact congrArg _ (ih h)
  | add _ _ i1 i2 =>
    exact congrArg₂ Term.add (i1 fun z m => h z (Finset.mem_union_left _ m))
      (i2 fun z m => h z (Finset.mem_union_right _ m))
  | mul _ _ i1 i2 =>
    exact congrArg₂ Term.mul (i1 fun z m => h z (Finset.mem_union_left _ m))
      (i2 fun z m => h z (Finset.mem_union_right _ m))

lemma instOdd_congr {σ₁ σ₂ : ℕ → Term} {φ : Formula} (h : ∀ z ∈ φ.freeVars, σ₁ z = σ₂ z) :
    fInstOdd σ₁ φ = fInstOdd σ₂ φ := by
  induction φ generalizing σ₁ σ₂ with
  | bot => rfl
  | eq _ _ =>
    exact congrArg₂ Formula.eq (term_instOdd_congr fun z m => h z (Finset.mem_union_left _ m))
      (term_instOdd_congr fun z m => h z (Finset.mem_union_right _ m))
  | imp _ _ i1 i2 =>
    exact congrArg₂ Formula.imp (i1 fun z m => h z (Finset.mem_union_left _ m))
      (i2 fun z m => h z (Finset.mem_union_right _ m))
  | all y _ ih =>
    refine congrArg (Formula.all (2 * y)) (ih fun z hz => ?_)
    by_cases hzy : z = y
    · subst hzy; simp
    · simp only [Function.update_of_ne hzy]; exact h z (Finset.mem_erase.mpr ⟨hzy, hz⟩)

lemma instOdd_comp_subst (φ : Formula) (x : ℕ) (t : Term) (σ : ℕ → Term)
    (hs : φ.Substitutable x t) :
    fInstOdd σ (φ.subst x t) = fInstOdd (Function.update σ x (tInstOdd σ t)) φ := by
  have ht : ∀ (σ : ℕ → Term) (u : Term), tInstOdd σ (u.subst x t) =
      tInstOdd (Function.update σ x (tInstOdd σ t)) u := fun σ u => by
    induction u with
    | var y => by_cases h : y = x <;> simp [Term.subst, tInstOdd, h]
    | zero => rfl
    | succ _ ih => exact congrArg Term.succ ih
    | add _ _ i1 i2 => exact congrArg₂ Term.add i1 i2
    | mul _ _ i1 i2 => exact congrArg₂ Term.mul i1 i2
  induction φ generalizing σ with
  | bot => rfl
  | eq a b => exact congrArg₂ Formula.eq (ht σ a) (ht σ b)
  | imp _ _ i1 i2 => exact congrArg₂ Formula.imp (i1 σ hs.1) (i2 σ hs.2)
  | all y ψ ih =>
    by_cases hyx : y = x
    · subst hyx; simp [Formula.subst, fInstOdd, Function.update_idem]
    · rcases hs with h | hnf | ⟨hy, hψ⟩
      · exact absurd h hyx
      · rw [subst_not_free (by simp [Formula.freeVars, hnf])]
        refine congrArg (Formula.all (2 * y)) (instOdd_congr fun z hz => ?_)
        by_cases hzy : z = y
        · subst hzy; simp
        · have hzx : z ≠ x := fun e => hnf (e ▸ hz)
          simp [Function.update_of_ne hzy, Function.update_of_ne hzx]
      · simp only [Formula.subst, hyx, ↓reduceIte, fInstOdd]
        rw [ih (Function.update σ y (.var (2 * y))) hψ, Function.update_comm (Ne.symm hyx)]
        have hteq : tInstOdd (Function.update σ y (.var (2 * y))) t = tInstOdd σ t :=
          term_instOdd_congr fun z hz =>
            Function.update_of_ne (fun e : z = y => hy (e ▸ hz)) _ σ
        rw [hteq]

def evenVar (x : ℕ) : Term := .var (2 * x)

lemma evenVar_update (x : ℕ) : Function.update evenVar x (.var (2 * x)) = evenVar :=
  funext fun z => by by_cases h : z = x <;> simp [evenVar, h]

lemma pa_toEven {φ : Formula} (h : PAProves φ) : PAProves (fInstOdd evenVar φ) := by
  have hev_vars : ∀ t : Term, (tInstOdd evenVar t).vars = t.vars.image (2 * ·) := fun t => by
    induction t with
    | var _ => simp [tInstOdd, evenVar, Term.vars]
    | zero => simp [tInstOdd, Term.vars]
    | succ _ ih => exact ih
    | add _ _ i1 i2 => simp [tInstOdd, Term.vars, i1, i2, Finset.image_union]
    | mul _ _ i1 i2 => simp [tInstOdd, Term.vars, i1, i2, Finset.image_union]
  have hev_fv : ∀ ψ : Formula, (fInstOdd evenVar ψ).freeVars = ψ.freeVars.image (2 * ·) := by
    intro ψ; induction ψ with
    | bot => simp [fInstOdd, Formula.freeVars]
    | eq a b =>
      simp [fInstOdd, Formula.freeVars, hev_vars a, hev_vars b, Finset.image_union]
    | imp _ _ i1 i2 => simp [fInstOdd, Formula.freeVars, i1, i2, Finset.image_union]
    | all y _ ih =>
      simp only [fInstOdd, evenVar_update, Formula.freeVars, ih]
      ext w; simp only [Finset.mem_erase, Finset.mem_image]
      exact ⟨fun ⟨hw, z, hz, e⟩ => ⟨z, ⟨by omega, hz⟩, e⟩,
        fun ⟨z, ⟨hz, hm⟩, e⟩ => ⟨by omega, z, hm, e⟩⟩
  have hev_sub : ∀ (ψ : Formula) (x : ℕ) (t : Term), ψ.Substitutable x t →
      (fInstOdd evenVar ψ).Substitutable (2 * x) (tInstOdd evenVar t) := by
    intro ψ x t hs; induction ψ with
    | bot | eq _ _ => trivial
    | imp _ _ i1 i2 => exact ⟨i1 hs.1, i2 hs.2⟩
    | all y _ ih =>
      simp only [fInstOdd, evenVar_update, Formula.Substitutable]
      rcases hs with rfl | hnf | ⟨hy, hθ⟩
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ?_)
        rw [hev_fv]; simp only [Finset.mem_image, not_exists, not_and]
        intro z hz; have : z ≠ x := fun e => hnf (e ▸ hz); omega
      · refine Or.inr (Or.inr ⟨?_, ih hθ⟩)
        rw [hev_vars]; simp only [Finset.mem_image, not_exists, not_and]
        intro z hz; have : z ≠ y := fun e => hy (e ▸ hz); omega
  have hev_subst : ∀ (ψ : Formula) (x : ℕ) (t : Term), ψ.Substitutable x t →
      fInstOdd evenVar (ψ.subst x t) = (fInstOdd evenVar ψ).subst (2 * x) (tInstOdd evenVar t) := by
    intro ψ x t hs
    rw [instOdd_comp_subst ψ x t evenVar hs, ← instOdd_subst_eq ψ evenVar x (tInstOdd evenVar t)
      (fun z _ hzx => by simp [evenVar, Term.vars]; omega), evenVar_update]
  induction h with
  | propK _ _ => exact .propK _ _
  | propS _ _ _ => exact .propS _ _ _
  | dne _ => exact .dne _
  | allElim x ψ t hs =>
    simp only [fInstOdd, evenVar_update, hev_subst ψ x t hs]
    exact .allElim (2 * x) _ _ (hev_sub ψ x t hs)
  | allImp x _ _ => simp only [fInstOdd, evenVar_update]; exact .allImp (2 * x) _ _
  | allIntro x ψ hnf =>
    simp only [fInstOdd, evenVar_update]
    refine .allIntro (2 * x) _ ?_
    rw [hev_fv]; simp only [Finset.mem_image, not_exists, not_and]
    intro z hz; have : z ≠ x := fun e => hnf (e ▸ hz); omega
  | eqRefl _ => exact .eqRefl _
  | eqSubst x ψ t₁ t₂ s1 s2 =>
    simp only [fInstOdd, hev_subst ψ x t₁ s1, hev_subst ψ x t₂ s2]
    exact .eqSubst (2 * x) _ _ _ (hev_sub ψ x t₁ s1) (hev_sub ψ x t₂ s2)
  | succNeZero =>
    simpa [fInstOdd, evenVar_update, tInstOdd, evenVar, Formula.neg] using
      PAProves.succNeZero
  | succInj =>
    have h1 := PAProves.mp (.allElim 0
      (.all 1 ((Formula.eq (.succ (.var 0)) (.succ (.var 1))).imp (.eq (.var 0) (.var 1))))
      (.var 0) (Or.inr (Or.inr ⟨by simp [Term.vars], trivial, trivial⟩))) .succInj
    simp only [Formula.subst, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Term.subst] at h1
    have h2 := PAProves.gen 0 (PAProves.gen 2 (PAProves.mp (.allElim 1
      ((Formula.eq (.succ (.var 0)) (.succ (.var 1))).imp (.eq (.var 0) (.var 1)))
      (.var 2) ⟨trivial, trivial⟩) h1))
    simpa [fInstOdd, evenVar_update, tInstOdd, evenVar, Formula.subst, Term.subst]
      using h2
  | addZero => simpa [fInstOdd, evenVar_update, tInstOdd, evenVar] using PAProves.addZero
  | addSucc =>
    have h1 := PAProves.mp (.allElim 0
      (.all 1 (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1)))))
      (.var 0) (Or.inr (Or.inr ⟨by simp [Term.vars], trivial⟩))) .addSucc
    simp only [Formula.subst, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Term.subst] at h1
    have h2 := PAProves.gen 0 (PAProves.gen 2 (PAProves.mp (.allElim 1
      (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1))))
      (.var 2) trivial) h1))
    simpa [fInstOdd, evenVar_update, tInstOdd, evenVar, Formula.subst, Term.subst]
      using h2
  | mulZero => simpa [fInstOdd, evenVar_update, tInstOdd, evenVar] using PAProves.mulZero
  | mulSucc =>
    have h1 := PAProves.mp (.allElim 0
      (.all 1 (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0))))
      (.var 0) (Or.inr (Or.inr ⟨by simp [Term.vars], trivial⟩))) .mulSucc
    simp only [Formula.subst, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Term.subst] at h1
    have h2 := PAProves.gen 0 (PAProves.gen 2 (PAProves.mp (.allElim 1
      (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0)))
      (.var 2) trivial) h1))
    simpa [fInstOdd, evenVar_update, tInstOdd, evenVar, Formula.subst, Term.subst]
      using h2
  | induction x ψ =>
    simp only [fInstOdd, evenVar_update,
      hev_subst ψ x .zero (substitutable_of_closed ψ x (u := .zero) rfl),
      hev_subst ψ x (.succ (.var x)) (substitutable_succ_self ψ x)]
    exact .induction (2 * x) (fInstOdd evenVar ψ)
  | mp _ _ i1 i2 => exact .mp i1 i2
  | gen x _ ih => simp only [fInstOdd, evenVar_update]; exact .gen (2 * x) ih

lemma pa_instOdd {φ : Formula} (h : PAProves φ) (ρ : ℕ → OddTerm) :
    PAProves (fInstOdd (fun x => (ρ x).1) φ) := by
  have hfin : ∀ (s : Finset ℕ) (σ : ℕ → Term),
      (∀ z, z ∉ s → σ z = .var (2 * z)) → (∀ z ∈ s, IsOddTerm (σ z)) →
      PAProves (fInstOdd σ φ) := fun s =>
    Finset.induction_on s
      (fun σ h0 _ => by
        rw [show σ = evenVar from funext fun z => h0 z (Finset.notMem_empty z)]
        exact pa_toEven h)
      (fun x t hxt ih σ h0 hodd => by
        let σ' := Function.update σ x (.var (2 * x))
        have h1 : PAProves (.all (2 * x) (fInstOdd σ' φ)) :=
          .gen (2 * x) (ih σ'
            (fun z hz => by
              by_cases hzx : z = x
              · subst hzx; simp [σ']
              · simp only [σ', Function.update_of_ne hzx]; exact h0 z (by simp [hzx, hz]))
            (fun z hz => by
              have hzx : z ≠ x := fun e => hxt (e ▸ hz)
              simp only [σ', Function.update_of_ne hzx]
              exact hodd z (Finset.mem_insert_of_mem hz)))
        let u : OddTerm := ⟨σ x, hodd x (Finset.mem_insert_self x t)⟩
        have h2 := PAProves.mp (.allElim (2 * x) _ u.1 (instOdd_sub_odd φ σ' x u)) h1
        have heq := instOdd_subst_eq φ σ x u.1 (fun z _ hzx => by
          by_cases hzt : z ∈ t
          · exact oddTerm_not_even ⟨σ z, hodd z (Finset.mem_insert_of_mem hzt)⟩ x
          · rw [h0 z (by simp [hzx, hzt])]; simp [Term.vars]; omega)
        dsimp only [σ', u] at h2 heq
        rwa [heq, Function.update_eq_self] at h2)
  have h1 := hfin φ.freeVars (fun z => if z ∈ φ.freeVars then (ρ z).1 else .var (2 * z))
    (fun z hz => by simp [hz]) (fun z hz => by simp [hz]; exact (ρ z).2)
  rwa [instOdd_congr (σ₂ := fun x => (ρ x).1) (fun z hz => by simp [hz])] at h1

/-- Bound-variable equivalence: `PA ⊢ (fInstOdd evenVar φ) ↔ φ` for every sentence `φ`. -/
def fInstId (σ : ℕ → Term) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq (tInstOdd σ a) (tInstOdd σ b)
  | .imp a b => .imp (fInstId σ a) (fInstId σ b)
  | .all x ψ => .all x (fInstId (Function.update σ x (.var x)) ψ)

lemma instId_self (φ : Formula) : fInstId Term.var φ = φ := by
  have ht : ∀ t : Term, tInstOdd Term.var t = t := fun t => by
    induction t with
    | var _ | zero => rfl
    | succ _ ih => exact congrArg Term.succ ih
    | add _ _ i1 i2 => exact congrArg₂ Term.add i1 i2
    | mul _ _ i1 i2 => exact congrArg₂ Term.mul i1 i2
  have hu : ∀ x, Function.update Term.var x (.var x) = Term.var :=
    fun x => funext fun z => by by_cases h : z = x <;> simp [h]
  induction φ with
  | bot => rfl
  | eq a b => exact congrArg₂ Formula.eq (ht a) (ht b)
  | imp _ _ i1 i2 => exact congrArg₂ Formula.imp i1 i2
  | all x _ ih => dsimp only [fInstId]; rw [hu x, ih]

lemma instId_subst_eq (φ : Formula) (σ : ℕ → Term) (x : ℕ) (u : Term)
    (hσ : ∀ z ∈ φ.freeVars, z ≠ x → x ∉ (σ z).vars) :
    (fInstId (Function.update σ x (.var x)) φ).subst x u = fInstId (Function.update σ x u) φ := by
  have ht : ∀ (σ : ℕ → Term) (t : Term), (∀ z ∈ t.vars, z ≠ x → x ∉ (σ z).vars) →
      (tInstOdd (Function.update σ x (.var x)) t).subst x u =
        tInstOdd (Function.update σ x u) t := fun σ t hs => by
    induction t with
    | var z =>
      by_cases h : z = x
      · subst h; simp [tInstOdd, Term.subst]
      · simp [tInstOdd, h, term_subst_not_mem (hs z (Finset.mem_singleton_self z) h)]
    | zero => rfl
    | succ _ ih => exact congrArg _ (ih hs)
    | add _ _ i1 i2 =>
      exact congrArg₂ Term.add (i1 fun z m => hs z (Finset.mem_union_left _ m))
        (i2 fun z m => hs z (Finset.mem_union_right _ m))
    | mul _ _ i1 i2 =>
      exact congrArg₂ Term.mul (i1 fun z m => hs z (Finset.mem_union_left _ m))
        (i2 fun z m => hs z (Finset.mem_union_right _ m))
  induction φ generalizing σ with
  | bot => rfl
  | eq a b =>
    exact congrArg₂ Formula.eq (ht σ a fun z m => hσ z (Finset.mem_union_left _ m))
      (ht σ b fun z m => hσ z (Finset.mem_union_right _ m))
  | imp _ _ i1 i2 =>
    exact congrArg₂ Formula.imp (i1 σ (fun z m => hσ z (Finset.mem_union_left _ m)))
      (i2 σ (fun z m => hσ z (Finset.mem_union_right _ m)))
  | all y _ ih =>
    by_cases h : y = x
    · subst h; simp [fInstId, Formula.subst, Function.update_idem]
    · simp only [fInstId, Formula.subst, h, ↓reduceIte]
      rw [Function.update_comm (Ne.symm h), Function.update_comm (f := σ) (Ne.symm h)]
      refine congrArg (Formula.all y) (ih (Function.update σ y (.var y)) fun z hz hzx => ?_)
      by_cases hzy : z = y
      · subst hzy; simp [Term.vars]; omega
      · simp only [Function.update_of_ne hzy]; exact hσ z (Finset.mem_erase.mpr ⟨hzy, hz⟩) hzx

lemma pa_andI {φ ψ : Formula} (h₁ : PAProves φ) (h₂ : PAProves ψ) : PAProves (φ.and ψ) :=
  show Ctx [φ.imp ψ.neg] .bot from
    ctx_mp (ctx_mp (ctx_hyp List.mem_cons_self) (ctx_of_pa h₁)) (ctx_of_pa h₂)

lemma pa_andE1 {φ ψ : Formula} (h : PAProves (φ.and ψ)) : PAProves φ :=
  ctx_byContra (Γ := []) <| ctx_mp (ctx_of_pa h) <|
    show Ctx [φ, φ.neg] ψ.neg from ctx_exfalso <|
      ctx_mp (ctx_hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_hyp List.mem_cons_self)

lemma pa_andE2 {φ ψ : Formula} (h : PAProves (φ.and ψ)) : PAProves ψ :=
  ctx_byContra (Γ := []) <| ctx_mp (ctx_of_pa h) <|
    show Ctx [φ, ψ.neg] ψ.neg from ctx_hyp (List.mem_cons_of_mem _ List.mem_cons_self)

lemma pa_iff_imp {a₁ a₂ b₁ b₂ : Formula}
    (ha : PAProves (a₁.iff a₂)) (hb : PAProves (b₁.iff b₂)) :
    PAProves ((a₁.imp b₁).iff (a₂.imp b₂)) :=
  pa_andI
    (show Ctx [a₂, a₁.imp b₁] b₂ from ctx_mp (ctx_of_pa (pa_andE1 hb))
      (ctx_mp (ctx_hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_mp (ctx_of_pa (pa_andE2 ha)) (ctx_hyp List.mem_cons_self))))
    (show Ctx [a₁, a₂.imp b₂] b₁ from ctx_mp (ctx_of_pa (pa_andE2 hb))
      (ctx_mp (ctx_hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (ctx_mp (ctx_of_pa (pa_andE1 ha)) (ctx_hyp List.mem_cons_self))))

lemma pa_all_alpha {x₁ x₂ c : ℕ} {a b : Formula}
    (hca : fMaxVar a ≤ c) (hcb : fMaxVar b ≤ c) (hx₁ : x₁ < c) (hx₂ : x₂ < c)
    (hab : PAProves ((a.subst x₁ (.var c)).imp (b.subst x₂ (.var c)))) :
    PAProves ((Formula.all x₁ a).imp (.all x₂ b)) := by
  have h1 : Ctx [.all x₁ a] (.all c (b.subst x₂ (.var c))) :=
    ctx_allI
      (by intro θ m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m
          exact not_mem_freeVars_of_maxVar_le (by simp [fMaxVar]; exact ⟨hx₁, hca⟩))
      (ctx_mp (ctx_of_pa hab)
        (ctx_mp (ctx_of_pa (.allElim x₁ a (.var c) (substitutable_of_maxVar_le x₁ hca)))
          (ctx_hyp (Γ := [.all x₁ a]) List.mem_cons_self)))
  have h2 : PAProves ((Formula.all c (b.subst x₂ (.var c))).imp (.all x₂ b)) := by
    refine ctx_allI (Γ := [.all c (b.subst x₂ (.var c))]) ?_ ?_
    · intro θ m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m; subst m
      intro hm; exact subst_var_not_free b (by omega) (Finset.mem_erase.mp hm).2
    · have h3 := ctx_mp (ctx_of_pa (.allElim c (b.subst x₂ (.var c)) (.var x₂)
        (subst_var_sub_back hcb))) (ctx_hyp (Γ := [.all c (b.subst x₂ (.var c))]) List.mem_cons_self)
      rwa [subst_var_cancel hcb] at h3
  exact ctx_mp (Γ := [.all x₁ a]) (ctx_of_pa h2) h1

lemma pa_instOdd_iff_instId (φ : Formula) : ∀ (B : ℕ) (σ : ℕ → ℕ),
    (∀ z ∈ φ.freeVars, B ≤ σ z) → 2 * fMaxVar φ ≤ B →
    PAProves ((fInstOdd (fun z => .var (σ z)) φ).iff (fInstId (fun z => .var (σ z)) φ)) := by
  induction φ with
  | bot => intro _ _ _ _; exact pa_andI (pa_id _) (pa_id _)
  | eq _ _ => intro _ _ _ _; exact pa_andI (pa_id _) (pa_id _)
  | imp a b i1 i2 =>
    intro B σ hσ hB; simp only [fMaxVar] at hB
    have ha : 2 * fMaxVar a ≤ B := by have := Nat.le_max_left (fMaxVar a) (fMaxVar b); omega
    have hb : 2 * fMaxVar b ≤ B := by have := Nat.le_max_right (fMaxVar a) (fMaxVar b); omega
    exact pa_iff_imp (i1 B σ (fun z m => hσ z (Finset.mem_union_left _ m)) ha)
      (i2 B σ (fun z m => hσ z (Finset.mem_union_right _ m)) hb)
  | all x ψ ih =>
    intro B σ hσ hB
    have hxB : 2 * x < B := by
      simp only [fMaxVar] at hB
      have := Nat.le_max_left (x + 1) (fMaxVar ψ); omega
    have hψB : 2 * fMaxVar ψ ≤ B := by
      simp only [fMaxVar] at hB
      have := Nat.le_max_right (x + 1) (fMaxVar ψ); omega
    let a := fInstOdd (Function.update (fun z => Term.var (σ z)) x (.var (2 * x))) ψ
    let b := fInstId (Function.update (fun z => Term.var (σ z)) x (.var x)) ψ
    let c := max B (max (fMaxVar a) (fMaxVar b)) + 1
    have hupd : Function.update (fun z => Term.var (σ z)) x (.var c) =
        fun z => Term.var (Function.update σ x c z) :=
      funext fun z => by by_cases h : z = x <;> simp [h]
    have ha_eq : a.subst (2 * x) (.var c) = fInstOdd (fun z => .var (Function.update σ x c z)) ψ := by
      rw [instOdd_subst_eq ψ _ x (.var c) (fun z hz hzx => by
        have := hσ z (Finset.mem_erase.mpr ⟨hzx, hz⟩); simp [Term.vars]; omega), hupd]
    have hb_eq : b.subst x (.var c) = fInstId (fun z => .var (Function.update σ x c z)) ψ := by
      rw [instId_subst_eq ψ _ x (.var c) (fun z hz hzx => by
        have := hσ z (Finset.mem_erase.mpr ⟨hzx, hz⟩); simp [Term.vars]; omega), hupd]
    have hih := ih B (Function.update σ x c) (fun z hz => by
      by_cases hzx : z = x
      · subst hzx; simp; omega
      · simp only [Function.update_of_ne hzx]; exact hσ z (Finset.mem_erase.mpr ⟨hzx, hz⟩)) hψB
    rw [← ha_eq, ← hb_eq] at hih
    have hca : fMaxVar a ≤ c := by
      have := le_trans (Nat.le_max_left (fMaxVar a) (fMaxVar b)) (Nat.le_max_right B _); omega
    have hcb : fMaxVar b ≤ c := by
      have := le_trans (Nat.le_max_right (fMaxVar a) (fMaxVar b)) (Nat.le_max_right B _); omega
    have hBc : B < c := by have := Nat.le_max_left B (max (fMaxVar a) (fMaxVar b)); omega
    exact pa_andI
      (pa_all_alpha hca hcb (by omega) (by omega) (pa_andE1 hih))
      (pa_all_alpha hcb hca (by omega) (by omega) (pa_andE2 hih))

lemma pa_of_toEven {φ : Formula} (hφ : φ.IsSentence) (h : PAProves (fInstOdd evenVar φ)) :
    PAProves φ := by
  let B := 2 * fMaxVar φ
  have hiff := pa_instOdd_iff_instId φ B (fun _ => B) (fun z hz => False.elim (Finset.notMem_empty z (hφ ▸ hz))) (le_refl B)
  have he1 : fInstOdd (fun _ => .var B) φ = fInstOdd evenVar φ :=
    instOdd_congr (fun z hz => False.elim (Finset.notMem_empty z (hφ ▸ hz)))
  have he2 : fInstId (fun _ => .var B) φ = φ := by
    have hc : ∀ (ψ : Formula) (σ₁ σ₂ : ℕ → Term),
        (∀ z ∈ ψ.freeVars, σ₁ z = σ₂ z) → fInstId σ₁ ψ = fInstId σ₂ ψ := fun ψ => by
      induction ψ with
      | bot => intro _ _ _; rfl
      | eq _ _ =>
        intro _ _ hs
        exact congrArg₂ Formula.eq (term_instOdd_congr fun z m => hs z (Finset.mem_union_left _ m))
          (term_instOdd_congr fun z m => hs z (Finset.mem_union_right _ m))
      | imp _ _ i1 i2 =>
        intro _ _ hs
        exact congrArg₂ Formula.imp (i1 _ _ fun z m => hs z (Finset.mem_union_left _ m))
          (i2 _ _ fun z m => hs z (Finset.mem_union_right _ m))
      | all y _ ih =>
        intro _ _ hs
        refine congrArg (Formula.all y) (ih _ _ fun z hz => ?_)
        by_cases hzy : z = y
        · subst hzy; simp
        · simp only [Function.update_of_ne hzy]; exact hs z (Finset.mem_erase.mpr ⟨hzy, hz⟩)
    rw [hc φ _ Term.var (fun z hz => False.elim (Finset.notMem_empty z (hφ ▸ hz))), instId_self]
  rw [he1, he2] at hiff
  exact .mp (pa_andE1 hiff) h

noncomputable def decodeFormula (n : ℕ) : Option Formula := by
  classical
  exact if h : ∃ φ : Formula, φ.code = n then some (Classical.choose h) else none

lemma decodeFormula_code (φ : Formula) : decodeFormula φ.code = some φ := by
  classical
  have hex : ∃ ψ : Formula, ψ.code = φ.code := ⟨φ, rfl⟩
  simp only [decodeFormula, dif_pos hex, Option.some.injEq]
  exact formula_code_injective (Classical.choose_spec hex)

noncomputable def hChain (φ₀ : Formula) : ℕ → List Formula
  | 0 => [φ₀]
  | n + 1 => by
    classical
    let Γ := hChain φ₀ n
    exact match decodeFormula n with
    | none => Γ
    | some ψ =>
      if ¬ Ctx (ψ :: Γ) .bot then
        match ψ with
        | .imp (.all x θ) .bot =>
          let c := 2 * max (list_maxVar (ψ :: Γ)) (fMaxVar θ) + 1
          (θ.subst x (.var c)).neg :: ψ :: Γ
        | _ => ψ :: Γ
      else ψ.neg :: Γ

lemma hChain_mono (φ₀ : Formula) {m n : ℕ} (h : m ≤ n) :
    ∀ θ ∈ hChain φ₀ m, θ ∈ hChain φ₀ n := by
  induction h with
  | refl => intro _ hm; exact hm
  | @step k _ ih =>
    intro θ hm; have hk := ih θ hm; classical
    simp only [hChain]
    cases decodeFormula k with
    | none => exact hk
    | some ψ =>
      by_cases hc : ¬ Ctx (ψ :: hChain φ₀ k) .bot <;> simp only [hc, ↓reduceIte]
      · cases ψ with
        | imp a b => cases a <;> cases b <;> simp [hk]
        | _ => simp [hk]
      · simp [hk]

lemma hChain_con {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) : ∀ n, ¬ Ctx (hChain φ₀ n) .bot
  | 0 => h0
  | n + 1 => by
    classical
    have ih := hChain_con h0 n
    simp only [hChain]
    cases decodeFormula n with
    | none => exact ih
    | some ψ =>
      by_cases hc : ¬ Ctx (ψ :: hChain φ₀ n) .bot <;> simp only [hc, ↓reduceIte]
      · cases ψ with
        | imp a b =>
          cases a with
          | all x θ =>
            cases b with
            | bot =>
              have hm1 := Nat.le_max_left (list_maxVar ((Formula.all x θ).neg :: hChain φ₀ n)) (fMaxVar θ)
              have hm2 := Nat.le_max_right (list_maxVar ((Formula.all x θ).neg :: hChain φ₀ n)) (fMaxVar θ)
              exact henkin_step_consistent hc List.mem_cons_self (by omega) (by omega)
            | _ => exact hc
          | _ => exact hc
        | _ => exact hc
      · exact fun hneg => ih (ctx_mp hneg (Classical.not_not.mp hc))

def hSet (φ₀ : Formula) : Set Formula := {ψ | ∃ n, ψ ∈ hChain φ₀ n}

lemma hSet_closed {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) {Γ : List Formula} {ψ : Formula}
    (hΓ : ∀ θ ∈ Γ, θ ∈ hSet φ₀) (hd : Ctx Γ ψ) : ψ ∈ hSet φ₀ := by
  classical
  have hbound : ∃ N, ∀ θ ∈ Γ, θ ∈ hChain φ₀ N := by
    clear hd; induction Γ with
    | nil => exact ⟨0, fun _ m => nomatch m⟩
    | cons a Γ ih =>
      obtain ⟨n₁, hn₁⟩ := hΓ a List.mem_cons_self
      obtain ⟨n₂, hn₂⟩ := ih (fun θ m => hΓ θ (List.mem_cons_of_mem a m))
      exact ⟨max n₁ n₂, fun θ m => (List.mem_cons.mp m).elim
        (fun e => e ▸ hChain_mono φ₀ (Nat.le_max_left _ _) _ hn₁)
        (fun hm => hChain_mono φ₀ (Nat.le_max_right _ _) _ (hn₂ θ hm))⟩
  obtain ⟨N, hN⟩ := hbound
  let k := ψ.code
  have hdec := decodeFormula_code ψ
  by_cases hc : ¬ Ctx (ψ :: hChain φ₀ k) .bot
  · refine ⟨k + 1, ?_⟩
    dsimp only [hChain]; rw [hdec]; dsimp only []; rw [if_pos hc]
    cases ψ with
    | imp a b => cases a <;> cases b <;> simp
    | _ => simp
  · exfalso
    have hneg : ψ.neg ∈ hChain φ₀ (k + 1) := by
      dsimp only [hChain]; rw [hdec]; dsimp only []; rw [if_neg hc]; exact List.mem_cons_self
    let M := max N (k + 1)
    exact hChain_con h0 M (ctx_mp
      (ctx_hyp (hChain_mono φ₀ (Nat.le_max_right _ _) _ hneg))
      (ctx_mono (fun θ m => hChain_mono φ₀ (Nat.le_max_left _ _) _ (hN θ m)) hd))

lemma hSet_pa {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) {ψ : Formula} (h : PAProves ψ) :
    ψ ∈ hSet φ₀ :=
  hSet_closed h0 (Γ := []) (fun _ m => nomatch m) h

lemma hSet_mp {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) {a b : Formula}
    (h₁ : a.imp b ∈ hSet φ₀) (h₂ : a ∈ hSet φ₀) : b ∈ hSet φ₀ :=
  hSet_closed h0 (Γ := [a, a.imp b])
    (fun _ m => by simp at m; exact m.elim (· ▸ h₂) (· ▸ h₁))
    (ctx_mp (ctx_hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_hyp List.mem_cons_self))

lemma hSet_or_neg (φ₀ ψ : Formula) : ψ ∈ hSet φ₀ ∨ ψ.neg ∈ hSet φ₀ := by
  classical
  let k := ψ.code; have hdec := decodeFormula_code ψ
  by_cases hc : ¬ Ctx (ψ :: hChain φ₀ k) .bot
  · refine Or.inl ⟨k + 1, ?_⟩
    dsimp only [hChain]; rw [hdec]; dsimp only []; rw [if_pos hc]
    cases ψ with
    | imp a b => cases a <;> cases b <;> simp
    | _ => simp
  · exact Or.inr ⟨k + 1, by
      dsimp only [hChain]; rw [hdec]; dsimp only []; rw [if_neg hc]; exact List.mem_cons_self⟩

lemma hSet_not_both {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) {ψ : Formula}
    (h₁ : ψ ∈ hSet φ₀) (h₂ : ψ.neg ∈ hSet φ₀) : False := by
  obtain ⟨n, hn⟩ := hSet_mp h0 h₂ h₁
  exact hChain_con h0 n (ctx_hyp hn)

lemma hSet_imp_iff {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) (a b : Formula) :
    a.imp b ∈ hSet φ₀ ↔ (a ∈ hSet φ₀ → b ∈ hSet φ₀) := by
  refine ⟨fun h ha => hSet_mp h0 h ha, fun h => ?_⟩
  rcases hSet_or_neg φ₀ a with ha | hna
  · exact hSet_mp h0 (hSet_pa h0 (.propK b a)) (h ha)
  · exact hSet_closed h0 (Γ := [a.neg]) (fun _ m => by simp at m; exact m ▸ hna)
      (show Ctx [a, a.neg] b from ctx_exfalso (ctx_mp
        (ctx_hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (ctx_hyp List.mem_cons_self)))

lemma hSet_henkin {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) (x : ℕ) (θ : Formula)
    (hall : ∀ u : OddTerm, θ.subst x u.1 ∈ hSet φ₀) : Formula.all x θ ∈ hSet φ₀ := by
  classical
  let ψ := (Formula.all x θ).neg; let k := ψ.code; have hdec := decodeFormula_code ψ
  by_cases hc : ¬ Ctx (ψ :: hChain φ₀ k) .bot
  · exfalso
    let c := 2 * max (list_maxVar (ψ :: hChain φ₀ k)) (fMaxVar θ) + 1
    have hw : (θ.subst x (.var c)).neg ∈ hSet φ₀ := ⟨k + 1, by
      dsimp only [hChain]; rw [hdec]; dsimp only []; rw [if_pos hc]; exact List.mem_cons_self⟩
    exact hSet_not_both h0 (hall ⟨.var c, fun z hz => by simp [Term.vars] at hz; omega⟩) hw
  · exact hSet_mp h0 (hSet_pa h0 (.dne _)) ⟨k + 1, by
      dsimp only [hChain]; rw [hdec]; dsimp only []; rw [if_neg hc]; exact List.mem_cons_self⟩

lemma hSet_eqSubst {φ₀ : Formula} (h0 : ¬ Ctx [φ₀] .bot) (f : Term → Formula)
    (hf : ∃ φ : Formula, ∀ u : OddTerm, φ.Substitutable 0 u.1 ∧ φ.subst 0 u.1 = f u.1)
    {a b : OddTerm} (he : Formula.eq a.1 b.1 ∈ hSet φ₀) (ha : f a.1 ∈ hSet φ₀) :
    f b.1 ∈ hSet φ₀ := by
  obtain ⟨φ, hφ⟩ := hf
  have h1 := hSet_mp h0 (hSet_mp h0 (hSet_pa h0 (.eqSubst 0 φ a.1 b.1 (hφ a).1 (hφ b).1)) he)
    ((hφ a).2.symm ▸ ha)
  rwa [(hφ b).2] at h1

/-- Gödel's completeness theorem for first-order Peano arithmetic `PA`. -/
theorem pa_complete {φ : Formula} (hφ : φ.IsSentence)
    (hsem : ∀ (M : Type) [PAModel M] (env : ℕ → M), Holds env φ) : PAProves φ := by
  by_contra hnot
  let φe := fInstOdd evenVar φ
  have h0 : ¬ Ctx [φe.neg] .bot := fun hb =>
    hnot (pa_of_toEven hφ (ctx_byContra (Γ := []) hb))
  have eq_refl : ∀ a : OddTerm, Formula.eq a.1 a.1 ∈ hSet φe.neg :=
    fun a => hSet_pa h0 (.eqRefl a.1)
  have eq_symm : ∀ {a b : OddTerm},
      Formula.eq a.1 b.1 ∈ hSet φe.neg → Formula.eq b.1 a.1 ∈ hSet φe.neg := fun {a b} h =>
    hSet_eqSubst h0 (fun t => .eq t a.1)
      ⟨.eq (.var 0) a.1, fun _ => ⟨trivial, by
        simp [Formula.subst, Term.subst, term_subst_not_mem (oddTerm_not_even a 0)]⟩⟩
      h (eq_refl a)
  have eq_trans : ∀ {a b c : OddTerm}, Formula.eq a.1 b.1 ∈ hSet φe.neg →
      Formula.eq b.1 c.1 ∈ hSet φe.neg → Formula.eq a.1 c.1 ∈ hSet φe.neg :=
    fun {a b c} h1 h2 =>
      hSet_eqSubst h0 (fun t => .eq a.1 t)
        ⟨.eq a.1 (.var 0), fun _ => ⟨trivial, by
          simp [Formula.subst, Term.subst, term_subst_not_mem (oddTerm_not_even a 0)]⟩⟩
        h2 h1
  let s : Setoid OddTerm :=
    ⟨fun a b => Formula.eq a.1 b.1 ∈ hSet φe.neg, eq_refl, eq_symm, eq_trans⟩
  let M := Quotient s
  let oZero : OddTerm := ⟨.zero, fun _ m => nomatch m⟩
  let oOne : OddTerm := ⟨.succ .zero, fun _ m => nomatch m⟩
  let oAdd : OddTerm → OddTerm → OddTerm := fun a b =>
    ⟨.add a.1 b.1, fun z m => (Finset.mem_union.mp m).elim (a.2 z) (b.2 z)⟩
  let oMul : OddTerm → OddTerm → OddTerm := fun a b =>
    ⟨.mul a.1 b.1, fun z m => (Finset.mem_union.mp m).elim (a.2 z) (b.2 z)⟩
  have add_wd : ∀ a₁ a₂ b₁ b₂ : OddTerm, s.r a₁ b₁ → s.r a₂ b₂ →
      s.r (oAdd a₁ a₂) (oAdd b₁ b₂) := fun a₁ a₂ b₁ b₂ h1 h2 =>
    eq_trans (b := oAdd b₁ a₂)
      (hSet_eqSubst h0 (fun t => .eq (.add a₁.1 a₂.1) (.add t a₂.1))
        ⟨.eq (.add a₁.1 a₂.1) (.add (.var 0) a₂.1), fun _ => ⟨trivial, by
          simp [Formula.subst, Term.subst, term_subst_not_mem (oddTerm_not_even a₁ 0),
            term_subst_not_mem (oddTerm_not_even a₂ 0)]⟩⟩ h1 (eq_refl (oAdd a₁ a₂)))
      (hSet_eqSubst h0 (fun t => .eq (.add b₁.1 a₂.1) (.add b₁.1 t))
        ⟨.eq (.add b₁.1 a₂.1) (.add b₁.1 (.var 0)), fun _ => ⟨trivial, by
          simp [Formula.subst, Term.subst, term_subst_not_mem (oddTerm_not_even b₁ 0),
            term_subst_not_mem (oddTerm_not_even a₂ 0)]⟩⟩ h2 (eq_refl (oAdd b₁ a₂)))
  have mul_wd : ∀ a₁ a₂ b₁ b₂ : OddTerm, s.r a₁ b₁ → s.r a₂ b₂ →
      s.r (oMul a₁ a₂) (oMul b₁ b₂) := fun a₁ a₂ b₁ b₂ h1 h2 =>
    eq_trans (b := oMul b₁ a₂)
      (hSet_eqSubst h0 (fun t => .eq (.mul a₁.1 a₂.1) (.mul t a₂.1))
        ⟨.eq (.mul a₁.1 a₂.1) (.mul (.var 0) a₂.1), fun _ => ⟨trivial, by
          simp [Formula.subst, Term.subst,
            term_subst_not_mem (oddTerm_not_even a₁ 0),
            term_subst_not_mem (oddTerm_not_even a₂ 0)]⟩⟩ h1 (eq_refl (oMul a₁ a₂)))
      (hSet_eqSubst h0 (fun t => .eq (.mul b₁.1 a₂.1) (.mul b₁.1 t))
        ⟨.eq (.mul b₁.1 a₂.1) (.mul b₁.1 (.var 0)), fun _ => ⟨trivial, by
          simp [Formula.subst, Term.subst, term_subst_not_mem (oddTerm_not_even b₁ 0),
            term_subst_not_mem (oddTerm_not_even a₂ 0)]⟩⟩ h2 (eq_refl (oMul b₁ a₂)))
  let _ : ArithStruct M :=
    { zero := Quotient.mk s oZero
      one := Quotient.mk s oOne
      add := Quotient.map₂ oAdd (fun _ _ h1 _ _ h2 => add_wd _ _ _ _ h1 h2)
      mul := Quotient.map₂ oMul (fun _ _ h1 _ _ h2 => mul_wd _ _ _ _ h1 h2) }
  have oSucc_eq : ∀ a : OddTerm,
      s.r (oAdd a oOne) ⟨.succ a.1, a.2⟩ := fun a => by
    have h1 := pa_instOdd .addSucc (fun i => if i = 0 then a else oZero)
    have h2 := PAProves.mp (.allElim 0 _ a.1 (instOdd_sub_odd _ _ 0 a)) h1
    simp only [fInstOdd, Formula.subst, show (2 * 1 : ℕ) ≠ 0 by omega, ↓reduceIte,
      tInstOdd, Term.subst] at h2
    have h3 : Formula.eq (.add a.1 (.succ .zero)) (.succ (.add a.1 .zero)) ∈ hSet φe.neg := by
      simpa [Formula.subst, Term.subst, term_subst_not_mem (oddTerm_not_even a 1)] using
        hSet_pa h0 (PAProves.mp (.allElim 2 _ .zero (by trivial)) h2)
    have h4 : Formula.eq (.add a.1 .zero) a.1 ∈ hSet φe.neg := by
      simpa [fInstOdd, Formula.subst, tInstOdd, Term.subst] using
        hSet_pa h0 (PAProves.mp (.allElim 0 _ a.1 (by trivial)) (pa_toEven .addZero))
    let sa0 : OddTerm := ⟨.succ (.add a.1 .zero), fun z hz => a.2 z (by simpa [Term.vars] using hz)⟩
    exact eq_trans (b := sa0) h3 (hSet_eqSubst h0 (fun t => .eq (.succ (.add a.1 .zero)) (.succ t))
      ⟨.eq (.succ (.add a.1 .zero)) (.succ (.var 0)), fun _ => ⟨trivial, by
        simp [Formula.subst, Term.subst, term_subst_not_mem (oddTerm_not_even a 0)]⟩⟩
      (a := oAdd a oZero) (b := a) h4 (eq_refl sa0))
  have tOdd : ∀ (ρ : ℕ → OddTerm) (t : Term), IsOddTerm (tInstOdd (fun x => (ρ x).1) t) := by
    intro ρ t; induction t with
    | var x => exact (ρ x).2
    | zero => intro _ m; cases m
    | succ _ ih => exact ih
    | add _ _ i1 i2 => intro z m; exact (Finset.mem_union.mp m).elim (i1 z) (i2 z)
    | mul _ _ i1 i2 => intro z m; exact (Finset.mem_union.mp m).elim (i1 z) (i2 z)
  have eval_eq : ∀ (ρ : ℕ → OddTerm) (t : Term),
      evalT (M := M) (fun x => Quotient.mk s (ρ x)) t =
        Quotient.mk s ⟨tInstOdd (fun x => (ρ x).1) t, tOdd ρ t⟩ := by
    intro ρ t; induction t with
    | var _ | zero => rfl
    | succ t ih =>
      show (evalT (fun x => Quotient.mk s (ρ x)) t) + Quotient.mk s oOne = _
      rw [ih]; exact Quotient.sound (oSucc_eq _)
    | add _ _ i1 i2 =>
      show evalT _ _ + evalT _ _ = _; rw [i1, i2]; rfl
    | mul _ _ i1 i2 =>
      show evalT _ _ * evalT _ _ = _; rw [i1, i2]; rfl
  have truth : ∀ (ψ : Formula) (ρ : ℕ → OddTerm),
      Holds (M := M) (fun x => Quotient.mk s (ρ x)) ψ ↔
        fInstOdd (fun x => (ρ x).1) ψ ∈ hSet φe.neg := by
    intro ψ; induction ψ with
    | bot =>
      intro _; simp only [Holds, fInstOdd, false_iff]
      exact fun ⟨n, hn⟩ => hChain_con h0 n (ctx_hyp hn)
    | eq a b =>
      intro ρ; simp only [Holds, eval_eq, fInstOdd]
      exact Quotient.eq (r := s)
    | imp a b i1 i2 =>
      intro ρ; simp only [Holds, fInstOdd, hSet_imp_iff h0, i1 ρ, i2 ρ]
    | all x θ ih =>
      intro ρ; simp only [Holds, fInstOdd]
      have hupd : ∀ u : OddTerm,
          (fun z => Quotient.mk s (Function.update ρ x u z)) =
            Function.update (fun z => Quotient.mk s (ρ z)) x (Quotient.mk s u) :=
        fun u => funext fun z => by by_cases h : z = x <;> simp [h]
      have hfu : ∀ u : OddTerm,
          Function.update (fun z => (ρ z).1) x u.1 = fun z => (Function.update ρ x u z).1 :=
        fun u => funext fun z => by by_cases h : z = x <;> simp [h]
      constructor
      · intro hall
        refine hSet_henkin h0 (2 * x) _ fun u => ?_
        rw [instOdd_subst_eq θ _ x u.1 (fun z _ _ => oddTerm_not_even (ρ z) x), hfu u]
        exact (ih (Function.update ρ x u)).mp (by rw [hupd u]; exact hall (Quotient.mk s u))
      · intro hall m
        refine Quotient.inductionOn m fun u => ?_
        rw [← hupd u, ih (Function.update ρ x u), ← hfu u,
          ← instOdd_subst_eq θ _ x u.1 (fun z _ _ => oddTerm_not_even (ρ z) x)]
        exact hSet_mp h0 (hSet_pa h0 (.allElim (2 * x) _ u.1 (instOdd_sub_odd θ _ x u))) hall
  have holds_pa : ∀ {ψ : Formula}, PAProves ψ → ∀ env : ℕ → M, Holds env ψ := by
    intro ψ hψ env
    let ρ : ℕ → OddTerm := fun x => Classical.choose (Quotient.exists_rep (env x))
    have hρ : (fun x => Quotient.mk s (ρ x)) = env :=
      funext fun x => Classical.choose_spec (Quotient.exists_rep (env x))
    rw [← hρ, truth ψ ρ]
    exact hSet_pa h0 (pa_instOdd hψ ρ)
  let _ : PAModel M :=
    { succ_ne_zero := fun a => holds_pa .succNeZero (fun _ => oZero |> Quotient.mk s) a
      succ_inj := fun {a b} => holds_pa .succInj (fun _ => Quotient.mk s oZero) a b
      add_zero' := fun a => holds_pa .addZero (fun _ => Quotient.mk s oZero) a
      add_succ' := fun a b => holds_pa .addSucc (fun _ => Quotient.mk s oZero) a b
      mul_zero' := fun a => holds_pa .mulZero (fun _ => Quotient.mk s oZero) a
      mul_succ' := fun a b => holds_pa .mulSucc (fun _ => Quotient.mk s oZero) a b
      ind_schema := fun x ψ env h0' hstep a =>
        holds_pa (.induction x ψ) env h0'
          (fun b hb => (Holds_subst (Function.update env x b)
            (substitutable_succ_self ψ x)).mpr (by simpa [evalT] using hstep b hb)) a }
  have htrue : Holds (M := M) (fun _ => Quotient.mk s oZero) φ :=
    hsem M (fun _ => Quotient.mk s oZero)
  rw [truth φ (fun _ => oZero), instOdd_congr (σ₂ := evenVar) (fun z hz => False.elim (Finset.notMem_empty z (hφ ▸ hz)))] at htrue
  exact hSet_not_both h0 htrue ⟨0, List.mem_singleton_self _⟩

/-! ### Ordered semiring structure, definable induction, CRT, and `β`-sequences in any `PAModel` -/

section InModel

variable {M : Type} [PAModel M]

/-- A predicate `P : M → Prop` is first-order definable (with parameters in `M`). -/
def Def1 (P : M → Prop) : Prop :=
  ∃ (x : ℕ) (φ : Formula) (env : ℕ → M), ∀ a : M, P a ↔ Holds (Function.update env x a) φ

/-- A predicate `P : (Fin k → M) → Prop` is first-order definable (with parameters in `M`). -/
def DefN : ∀ {k : ℕ}, ((Fin k → M) → Prop) → Prop
  | k, P => ∃ (φ : Formula) (env : ℕ → M),
      ∀ v : Fin k → M, P v ↔
        Holds (fun i => if h : i < k then v ⟨i, h⟩ else env i) φ

lemma def1_of_defN {P : M → Prop} (h : DefN (k := 1) (fun v => P (v 0))) : Def1 P := by
  obtain ⟨φ, env, hφ⟩ := h
  refine ⟨0, φ, env, fun a => (hφ fun _ => a).trans (Holds_congr fun i _ => ?_)⟩
  by_cases hi : i = 0
  · subst hi; simp
  · have : ¬ i < 1 := by omega
    simp [hi, this]

lemma Def1.ind {P : M → Prop} (hP : Def1 P) (h0 : P 0) (hs : ∀ a : M, P a → P (a + 1)) :
    ∀ a : M, P a := by
  obtain ⟨x, φ, env, hφ⟩ := hP
  intro a; rw [hφ a]
  refine PAModel.ind_schema x φ env ?_ (fun b hb => (hφ (b + 1)).mp (hs b ((hφ b).mpr hb))) a
  rw [Holds_subst env (substitutable_of_closed φ x (u := .zero) rfl)]
  exact (hφ 0).mp h0

/-- A term function `f : (Fin k → M) → M` is first-order term-definable with parameters. -/
def DefTerm {k : ℕ} (f : (Fin k → M) → M) : Prop :=
  ∃ (t : Term) (B : ℕ) (g : ℕ → M), k ≤ B ∧
    (∀ z ∈ t.vars, z < k ∨ z = B) ∧
    ∀ (env : ℕ → M), (∀ i, B ≤ i → env i = g i) →
      ∀ v : Fin k → M,
        evalT (fun i => if h : i < k then v ⟨i, h⟩ else env i) t = f v

def shiftVarsT (k d : ℕ) : Term → Term
  | .var i => .var (if i < k then i else i + d)
  | .zero => .zero
  | .succ t => .succ (shiftVarsT k d t)
  | .add a b => .add (shiftVarsT k d a) (shiftVarsT k d b)
  | .mul a b => .mul (shiftVarsT k d a) (shiftVarsT k d b)

def shiftVars (k d : ℕ) : Formula → Formula
  | .bot => .bot
  | .eq a b => .eq (shiftVarsT k d a) (shiftVarsT k d b)
  | .imp a b => .imp (shiftVars k d a) (shiftVars k d b)
  | .all x ψ => .all (if x < k then x else x + d) (shiftVars k d ψ)

lemma Holds_shiftVars (k d : ℕ) (φ : Formula) (env₁ env₂ : ℕ → M)
    (hlo : ∀ i < k, env₁ i = env₂ i) (hhi : ∀ i, k ≤ i → env₁ i = env₂ (i + d)) :
    Holds env₁ φ ↔ Holds env₂ (shiftVars k d φ) := by
  have ht : ∀ (e₁ e₂ : ℕ → M), (∀ i < k, e₁ i = e₂ i) →
      (∀ i, k ≤ i → e₁ i = e₂ (i + d)) → ∀ t : Term,
      evalT e₁ t = evalT e₂ (shiftVarsT k d t) := by
    intro e₁ e₂ hl hh t; induction t with
    | var i =>
      dsimp only [evalT, shiftVarsT]
      split_ifs with h
      · exact hl i h
      · exact hh i (by omega)
    | zero => rfl
    | succ _ ih => exact congrArg (· + 1) ih
    | add _ _ i1 i2 => exact congrArg₂ (· + ·) i1 i2
    | mul _ _ i1 i2 => exact congrArg₂ (· * ·) i1 i2
  induction φ generalizing env₁ env₂ with
  | bot => exact Iff.rfl
  | eq a b =>
    simp only [Holds, shiftVars, ht env₁ env₂ hlo hhi a, ht env₁ env₂ hlo hhi b]
  | imp a b i1 i2 =>
    exact imp_congr (i1 env₁ env₂ hlo hhi) (i2 env₁ env₂ hlo hhi)
  | all x ψ ih =>
    dsimp only [Holds, shiftVars]
    refine forall_congr' fun a => ih _ _ (fun i hi => ?_) (fun i hi => ?_)
    · by_cases h : i = x
      · subst h; simp [hi]
      · have hne : i ≠ (if x < k then x else x + d) := by split_ifs <;> omega
        rw [Function.update_of_ne h, Function.update_of_ne hne]; exact hlo i hi
    · by_cases h : i = x
      · subst h; rw [if_neg (show ¬ i < k by omega), Function.update_self, Function.update_self]
      · have hne : i + d ≠ (if x < k then x else x + d) := by split_ifs <;> omega
        rw [Function.update_of_ne h, Function.update_of_ne hne]; exact hhi i hi

lemma defN_combine {k : ℕ} (op : Prop → Prop → Prop) (fop : Formula → Formula → Formula)
    (hop : ∀ (e : ℕ → M) a b, Holds e (fop a b) ↔ op (Holds e a) (Holds e b))
    {P Q : (Fin k → M) → Prop} (hP : DefN P) (hQ : DefN Q) :
    DefN (fun v => op (P v) (Q v)) := by
  obtain ⟨φ₁, e₁, h₁⟩ := hP; obtain ⟨φ₂, e₂, h₂⟩ := hQ
  let B := max k (fMaxVar φ₁)
  let env : ℕ → M := fun i => if i < B then e₁ i else e₂ (i - (B - k))
  refine ⟨fop φ₁ (shiftVars k (B - k) φ₂), env, fun v => ?_⟩
  dsimp only []; rw [hop, h₁ v, h₂ v]
  have hc1 : Holds (fun i => if h : i < k then v ⟨i, h⟩ else e₁ i) φ₁ ↔
      Holds (fun i => if h : i < k then v ⟨i, h⟩ else env i) φ₁ :=
    Holds_congr fun i hi => by
      split_ifs with h
      · rfl
      · have hiB : i < B := by
          have : i < fMaxVar φ₁ := by
            by_contra hle; exact not_mem_freeVars_of_maxVar_le (by omega) hi
          exact lt_of_lt_of_le this (Nat.le_max_right _ _)
        simp [env, hiB]
  have hc2 := Holds_shiftVars k (B - k) φ₂
    (fun i => if h : i < k then v ⟨i, h⟩ else e₂ i)
    (fun i => if h : i < k then v ⟨i, h⟩ else env i)
    (fun i hi => by simp [hi])
    (fun i hi => by
      have h1 : ¬ i < k := by omega
      have hkB : k ≤ B := Nat.le_max_left _ _
      have h2 : ¬ i + (B - k) < k := by omega
      have h3 : ¬ i + (B - k) < B := by omega
      simp only [h1, h2, ↓reduceDIte, env, h3, ↓reduceIte]
      congr 1; omega)
  rw [hc1, hc2]

lemma defN_not {k : ℕ} {P : (Fin k → M) → Prop} (h : DefN P) : DefN (fun v => ¬ P v) := by
  obtain ⟨φ, env, hφ⟩ := h; exact ⟨φ.neg, env, fun v => not_congr (hφ v)⟩

lemma defN_and {k : ℕ} {P Q : (Fin k → M) → Prop} : DefN P → DefN Q → DefN (fun v => P v ∧ Q v) :=
  defN_combine And Formula.and fun _ _ _ => Holds_and _ _ _

lemma defN_or {k : ℕ} {P Q : (Fin k → M) → Prop} : DefN P → DefN Q → DefN (fun v => P v ∨ Q v) :=
  defN_combine Or fOr fun _ _ _ => Holds_or _ _ _

lemma defN_imp {k : ℕ} {P Q : (Fin k → M) → Prop} : DefN P → DefN Q → DefN (fun v => P v → Q v) :=
  defN_combine (fun a b => a → b) Formula.imp fun _ _ _ => Iff.rfl

lemma defN_all {k : ℕ} {P : (Fin (k + 1) → M) → Prop} (h : DefN P) :
    DefN (k := k) (fun v => ∀ a : M, P (Fin.snoc v a)) := by
  obtain ⟨φ, env, hφ⟩ := h
  refine ⟨.all k φ, env, fun v => forall_congr' fun a => (hφ _).trans (Holds_congr fun i _ => ?_)⟩
  by_cases hik : i < k
  · have h1 : i < k + 1 := by omega
    have h2 : i ≠ k := by omega
    simp [hik, h1, h2, Fin.snoc]
  · by_cases he : i = k
    · subst he; simp [Fin.snoc]
    · have h1 : ¬ i < k + 1 := by omega
      simp [hik, h1, he]

lemma defN_ex {k : ℕ} {P : (Fin (k + 1) → M) → Prop} (h : DefN P) :
    DefN (k := k) (fun v => ∃ a : M, P (Fin.snoc v a)) := by
  simpa only [not_forall, Classical.not_not] using defN_not (defN_all (defN_not h))

/-- A polynomial expression over `M` with variables in `Fin k` and arbitrary constants in `M`. -/
inductive PExpr (M : Type) (k : ℕ) : Type
  | var : Fin k → PExpr M k
  | const : M → PExpr M k
  | add : PExpr M k → PExpr M k → PExpr M k
  | mul : PExpr M k → PExpr M k → PExpr M k

def PExpr.eval {k : ℕ} (v : Fin k → M) : PExpr M k → M
  | .var i => v i
  | .const c => c
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

def PExpr.compile {k : ℕ} (base : ℕ) : PExpr M k → Term × List M
  | .var i => (.var i.1, [])
  | .const c => (.var base, [c])
  | .add a b =>
    let (ta, la) := a.compile base
    let (tb, lb) := b.compile (base + la.length)
    (.add ta tb, la ++ lb)
  | .mul a b =>
    let (ta, la) := a.compile base
    let (tb, lb) := b.compile (base + la.length)
    (.mul ta tb, la ++ lb)

lemma PExpr.compile_eval {k : ℕ} (e : PExpr M k) (base : ℕ) (hb : k ≤ base)
    (env : ℕ → M) (v : Fin k → M)
    (henv : ∀ j (hj : j < (e.compile base).2.length), env (base + j) = (e.compile base).2[j]) :
    evalT (fun i => if h : i < k then v ⟨i, h⟩ else env i) (e.compile base).1 = e.eval v := by
  induction e generalizing base with
  | var i => simp [PExpr.compile, PExpr.eval, evalT, i.2]
  | const c =>
    have hnk : ¬ base < k := by omega
    have h0 := henv 0 (by simp [PExpr.compile])
    simp [PExpr.compile, PExpr.eval, evalT, hnk] at h0 ⊢; exact h0
  | add a b i1 i2 =>
    simp only [PExpr.compile, PExpr.eval, evalT]
    rw [i1 base hb (fun j hj => by
        have h := henv j (by simp [PExpr.compile]; omega)
        simpa [PExpr.compile, List.getElem_append_left hj] using h),
      i2 (base + (a.compile base).2.length) (by omega) (fun j hj => by
        have h := henv ((a.compile base).2.length + j) (by simp [PExpr.compile]; omega)
        rw [← Nat.add_assoc] at h
        simpa [PExpr.compile, List.getElem_append_right (Nat.le_add_right _ _)] using h)]
  | mul a b i1 i2 =>
    simp only [PExpr.compile, PExpr.eval, evalT]
    rw [i1 base hb (fun j hj => by
        have h := henv j (by simp [PExpr.compile]; omega)
        simpa [PExpr.compile, List.getElem_append_left hj] using h),
      i2 (base + (a.compile base).2.length) (by omega) (fun j hj => by
        have h := henv ((a.compile base).2.length + j) (by simp [PExpr.compile]; omega)
        rw [← Nat.add_assoc] at h
        simpa [PExpr.compile, List.getElem_append_right (Nat.le_add_right _ _)] using h)]

lemma defN_eq {k : ℕ} (e₁ e₂ : PExpr M k) : DefN (fun v => e₁.eval v = e₂.eval v) := by
  let p₁ := e₁.compile k
  let p₂ := e₂.compile (k + p₁.2.length)
  let L := p₁.2 ++ p₂.2
  let env : ℕ → M := fun i => if h : i - k < L.length then L[i - k] else 0
  refine ⟨.eq p₁.1 p₂.1, env, fun v => ?_⟩
  simp only [Holds]
  rw [e₁.compile_eval k (le_refl k) env v (fun j hj => by
      have hlt : j < L.length := lt_of_lt_of_le hj (by simp [L, p₁])
      have hsub : k + j - k = j := by omega
      dsimp only [env]; simp only [hsub, hlt, ↓reduceDIte]
      exact List.getElem_append_left hj),
    e₂.compile_eval (k + p₁.2.length) (by omega) env v (fun j hj => by
      have hsub : k + p₁.2.length + j - k = p₁.2.length + j := by omega
      have hlt : p₁.2.length + j < L.length := by simp [L, p₂, hj]
      dsimp only [env]; simp only [hsub, hlt, ↓reduceDIte]
      simpa only [Nat.add_sub_cancel_left] using List.getElem_append_right (Nat.le_add_right p₁.2.length j))]

lemma def1_eq (e₁ e₂ : PExpr M 1) : Def1 (fun a => e₁.eval (fun _ => a) = e₂.eval (fun _ => a)) :=
  def1_of_defN (P := fun a => e₁.eval (fun _ => a) = e₂.eval (fun _ => a))
    (by have h := defN_eq e₁ e₂
        rwa [show (fun v : Fin 1 → M => e₁.eval v = e₂.eval v) =
          (fun v : Fin 1 → M => e₁.eval (fun _ => v 0) = e₂.eval (fun _ => v 0)) from
          funext fun v => by rw [show (fun _ : Fin 1 => v 0) = v from
            funext fun i => congrArg v (Fin.eq_zero i).symm]] at h)

/-! #### Commutative semiring, linear order, and strong induction on `M` -/

lemma m_zero_add (a : M) : 0 + a = a :=
  (def1_eq (.add (.const (0 : M)) (.var 0)) (.var 0)).ind (PAModel.add_zero' 0)
    (fun b ih => (by dsimp only [PExpr.eval] at ih ⊢; rw [PAModel.add_succ', ih])) a

lemma m_succ_add (a b : M) : (a + 1) + b = (a + b) + 1 :=
  (def1_eq (.add (.const (a + 1)) (.var 0)) (.add (.add (.const a) (.var 0)) (.const (1 : M)))).ind
    (by simp [PExpr.eval, PAModel.add_zero'])
    (fun c ih => (by dsimp only [PExpr.eval] at ih ⊢; rw [PAModel.add_succ', ih, PAModel.add_succ'])) b

lemma m_add_comm (a b : M) : a + b = b + a :=
  (def1_eq (.add (.const a) (.var 0)) (.add (.var 0) (.const a))).ind
    (by simp [PExpr.eval, PAModel.add_zero', m_zero_add])
    (fun c ih => (by dsimp only [PExpr.eval] at ih ⊢; rw [PAModel.add_succ', ih, m_succ_add])) b

lemma m_add_assoc (a b c : M) : a + b + c = a + (b + c) :=
  (def1_eq (.add (.add (.const a) (.const b)) (.var 0))
    (.add (.const a) (.add (.const b) (.var 0)))).ind
    (by simp [PExpr.eval, PAModel.add_zero'])
    (fun d ih => by
      dsimp only [PExpr.eval] at ih ⊢
      rw [PAModel.add_succ', ih, ← PAModel.add_succ', ← PAModel.add_succ']) c

lemma m_add_left_cancel {a b c : M} (h : a + b = a + c) : b = c := by
  revert h
  exact (def1_of_defN (P := fun x => x + b = x + c → b = c) (defN_imp
    (defN_eq (.add (.var 0) (.const b)) (.add (.var 0) (.const c)))
    (defN_eq (.const b) (.const c)))).ind
    (fun h => by simpa [m_zero_add] using h)
    (fun d ih h => ih (PAModel.succ_inj (by rw [← m_succ_add, ← m_succ_add]; exact h))) a

lemma m_zero_mul (a : M) : 0 * a = 0 :=
  (def1_eq (.mul (.const (0 : M)) (.var 0)) (.const (0 : M))).ind (PAModel.mul_zero' 0)
    (fun b ih => (by dsimp only [PExpr.eval] at ih ⊢; rw [PAModel.mul_succ', PAModel.add_zero', ih])) a

lemma m_succ_mul (a b : M) : (a + 1) * b = a * b + b :=
  (def1_eq (.mul (.const (a + 1)) (.var 0)) (.add (.mul (.const a) (.var 0)) (.var 0))).ind
    (by simp [PExpr.eval, PAModel.mul_zero', PAModel.add_zero'])
    (fun c ih => by
      dsimp only [PExpr.eval] at ih ⊢
      rw [PAModel.mul_succ', PAModel.mul_succ', ih, m_add_assoc, m_add_assoc]
      congr 1
      rw [← m_add_assoc c a 1, m_add_comm c a, m_add_assoc]) b

lemma m_mul_comm (a b : M) : a * b = b * a :=
  (def1_eq (.mul (.const a) (.var 0)) (.mul (.var 0) (.const a))).ind
    (by simp [PExpr.eval, PAModel.mul_zero', m_zero_mul])
    (fun c ih => by dsimp only [PExpr.eval] at ih ⊢; rw [PAModel.mul_succ', ih, m_succ_mul]) b

lemma m_left_distrib (a b c : M) : a * (b + c) = a * b + a * c :=
  (def1_eq (.mul (.const a) (.add (.const b) (.var 0)))
    (.add (.mul (.const a) (.const b)) (.mul (.const a) (.var 0)))).ind
    (by simp [PExpr.eval, PAModel.add_zero', PAModel.mul_zero'])
    (fun d ih => by
      dsimp only [PExpr.eval] at ih ⊢
      rw [PAModel.add_succ', PAModel.mul_succ', ih, m_add_assoc, ← PAModel.mul_succ']) c

lemma m_right_distrib (a b c : M) : (a + b) * c = a * c + b * c := by
  rw [m_mul_comm, m_left_distrib, m_mul_comm c a, m_mul_comm c b]

lemma m_mul_assoc (a b c : M) : a * b * c = a * (b * c) :=
  (def1_eq (.mul (.mul (.const a) (.const b)) (.var 0))
    (.mul (.const a) (.mul (.const b) (.var 0)))).ind
    (by simp [PExpr.eval, PAModel.mul_zero'])
    (fun d ih => by
      dsimp only [PExpr.eval] at ih ⊢
      rw [PAModel.mul_succ', ih, ← m_left_distrib, ← PAModel.mul_succ']) c

lemma m_mul_one (a : M) : a * 1 = a := by
  have := PAModel.mul_succ' a 0
  rwa [m_zero_add, PAModel.mul_zero', m_zero_add] at this

noncomputable instance mCommSemiring : CommSemiring M where
  add := (· + ·)
  add_assoc := m_add_assoc
  zero := 0
  zero_add := m_zero_add
  add_zero := PAModel.add_zero'
  nsmul := nsmulRec
  add_comm := m_add_comm
  mul := (· * ·)
  left_distrib := m_left_distrib
  right_distrib := m_right_distrib
  zero_mul := m_zero_mul
  mul_zero := PAModel.mul_zero'
  mul_assoc := m_mul_assoc
  one := 1
  one_mul a := by rw [m_mul_comm, m_mul_one]
  mul_one := m_mul_one
  mul_comm := m_mul_comm

lemma m_zero_or_succ (a : M) : a = 0 ∨ ∃ b : M, a = b + 1 :=
  (def1_of_defN (P := fun x => x = 0 ∨ ∃ b : M, x = b + 1)
    (defN_or (defN_eq (k := 1) (.var 0) (.const (0 : M)))
      (by simpa [PExpr.eval, Fin.snoc] using
        defN_ex (defN_eq (k := 2) (.var 0) (.add (.var 1) (.const (1 : M))))))).ind
    (Or.inl rfl) (fun b _ => Or.inr ⟨b, rfl⟩) a

lemma m_eq_zero_of_add {a b : M} (h : a + b = 0) : b = 0 := by
  rcases m_zero_or_succ b with rfl | ⟨c, rfl⟩
  · rfl
  · rw [PAModel.add_succ'] at h; exact (PAModel.succ_ne_zero _ h).elim

def mLe (a b : M) : Prop := ∃ d : M, b = a + d
def mLt (a b : M) : Prop := ∃ d : M, b = a + (d + 1)
def mDvd (a b : M) : Prop := ∃ k : M, b = a * k

def PExpr.wk {k : ℕ} : PExpr M k → PExpr M (k + 1)
  | .var i => .var i.castSucc
  | .const c => .const c
  | .add a b => .add a.wk b.wk
  | .mul a b => .mul a.wk b.wk

@[simp] lemma PExpr.wk_eval {k : ℕ} (e : PExpr M k) (v : Fin k → M) (a : M) :
    e.wk.eval (Fin.snoc v a) = e.eval v := by
  induction e with
  | var i => simp [PExpr.wk, PExpr.eval, Fin.snoc_castSucc]
  | const _ => rfl
  | add _ _ i1 i2 => exact congrArg₂ (· + ·) i1 i2
  | mul _ _ i1 i2 => exact congrArg₂ (· * ·) i1 i2

lemma defN_le {k : ℕ} (e₁ e₂ : PExpr M k) : DefN (fun v => mLe (e₁.eval v) (e₂.eval v)) := by
  simpa only [mLe, PExpr.eval, PExpr.wk_eval, Fin.snoc_last] using
    defN_ex (defN_eq e₂.wk (.add e₁.wk (.var (Fin.last k))))

lemma defN_lt {k : ℕ} (e₁ e₂ : PExpr M k) : DefN (fun v => mLt (e₁.eval v) (e₂.eval v)) := by
  simpa only [mLt, PExpr.eval, PExpr.wk_eval, Fin.snoc_last] using
    defN_ex (defN_eq e₂.wk (.add e₁.wk (.add (.var (Fin.last k)) (.const (1 : M)))))

lemma defN_dvd {k : ℕ} (e₁ e₂ : PExpr M k) : DefN (fun v => mDvd (e₁.eval v) (e₂.eval v)) := by
  simpa only [mDvd, PExpr.eval, PExpr.wk_eval, Fin.snoc_last] using
    defN_ex (defN_eq e₂.wk (.mul e₁.wk (.var (Fin.last k))))

lemma mLt_irrefl (a : M) : ¬ mLt a a := by
  rintro ⟨d, h⟩
  have h0 : 0 = d + 1 := m_add_left_cancel (a := a) (by rwa [PAModel.add_zero'])
  exact PAModel.succ_ne_zero d h0.symm

lemma mLt_trans {a b c : M} : mLt a b → mLt b c → mLt a c := by
  rintro ⟨d₁, rfl⟩ ⟨d₂, rfl⟩
  exact ⟨d₁ + 1 + d₂, by rw [m_add_assoc, PAModel.add_succ']⟩

lemma mNot_lt_zero (a : M) : ¬ mLt a 0 := by
  rintro ⟨d, h⟩; rw [PAModel.add_succ'] at h; exact PAModel.succ_ne_zero _ h.symm

lemma mLt_succ_iff (a b : M) : mLt a (b + 1) ↔ mLt a b ∨ a = b := by
  constructor
  · rintro ⟨d, h⟩
    rw [PAModel.add_succ'] at h
    have hb := PAModel.succ_inj h
    rcases m_zero_or_succ d with rfl | ⟨e, rfl⟩
    · exact Or.inr (by rw [hb, PAModel.add_zero'])
    · exact Or.inl ⟨e, hb⟩
  · rintro (⟨d, rfl⟩ | rfl)
    · exact ⟨d + 1, by rw [← PAModel.add_succ', ← PAModel.add_succ']⟩
    · exact ⟨0, by rw [m_zero_add]⟩

lemma mLe_iff (a b : M) : mLe a b ↔ mLt a b ∨ a = b := by
  constructor
  · rintro ⟨d, rfl⟩
    rcases m_zero_or_succ d with rfl | ⟨e, rfl⟩
    · exact Or.inr (PAModel.add_zero' a).symm
    · exact Or.inl ⟨e, rfl⟩
  · rintro (⟨d, rfl⟩ | rfl)
    · exact ⟨d + 1, rfl⟩
    · exact ⟨0, (PAModel.add_zero' a).symm⟩

lemma m_trichotomy (a b : M) : mLt a b ∨ a = b ∨ mLt b a := by
  refine (def1_of_defN (P := fun x => mLt a x ∨ a = x ∨ mLt x a)
    (defN_or (defN_lt (k := 1) (.const a) (.var 0))
      (defN_or (defN_eq (.const a) (.var 0)) (defN_lt (.var 0) (.const a))))).ind ?_ ?_ b
  · rcases m_zero_or_succ a with rfl | ⟨c, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨c, by rw [m_zero_add]⟩)
  · rintro c (h | rfl | ⟨d, hd⟩)
    · exact Or.inl ((mLt_succ_iff a c).mpr (Or.inl h))
    · exact Or.inl ((mLt_succ_iff a a).mpr (Or.inr rfl))
    · rcases m_zero_or_succ d with rfl | ⟨e, rfl⟩
      · exact Or.inr (Or.inl (by rw [hd, m_zero_add]))
      · exact Or.inr (Or.inr ⟨e, by rw [hd]; ring⟩)

lemma m_not_lt {a b : M} : ¬ mLt a b ↔ mLe b a := by
  rw [mLe_iff]
  rcases m_trichotomy a b with h | rfl | h
  · refine ⟨fun hn => (hn h).elim, fun hr _ => ?_⟩
    rcases hr with h2 | he
    · exact mLt_irrefl a (mLt_trans h h2)
    · exact mLt_irrefl a (he ▸ h)
  · exact ⟨fun _ => Or.inr rfl, fun _ => mLt_irrefl a⟩
  · exact ⟨fun _ => Or.inl h, fun _ h2 => mLt_irrefl a (mLt_trans h2 h)⟩

lemma DefN.strong_ind {P : M → Prop} (hP : DefN (k := 1) (fun v => P (v 0)))
    (hstep : ∀ a : M, (∀ b : M, mLt b a → P b) → P a) : ∀ a : M, P a := by
  have hP2 : DefN (k := 2) (fun v => P (v 1)) := by
    obtain ⟨φ, env, hφ⟩ := hP
    refine ⟨shiftVars 0 1 φ, fun i => env (i - 1), fun v => (hφ fun _ => v 1).trans ?_⟩
    exact Holds_shiftVars 0 1 φ _ _ (fun _ h => nomatch h) fun i _ => by
      cases i with
      | zero => simp
      | succ j =>
        have h1 : ¬ j + 1 < 1 := by omega
        have h2 : ¬ j + 2 < 2 := by omega
        simp [h1, h2]
  have hQ : Def1 (fun a => ∀ b : M, mLt b a → P b) :=
    def1_of_defN (defN_all (defN_imp (defN_lt (M := M) (k := 2) (.var 1) (.var 0)) hP2))
  have hall : ∀ a, ∀ b, mLt b a → P b := hQ.ind
    (fun b hb => (mNot_lt_zero b hb).elim)
    (fun a ih b hb => ((mLt_succ_iff b a).mp hb).elim (ih b) fun e => e ▸ hstep a ih)
  exact fun a => hstep a (hall a)

/-! #### Euclidean division, Bézout, CRT, and `β`-sequence extension in `M` -/

lemma m_div_mod (a : M) {m : M} (hm : m ≠ 0) : ∃ q r : M, a = m * q + r ∧ mLt r m := by
  refine (def1_of_defN (P := fun x => ∃ q r : M, x = m * q + r ∧ mLt r m)
    (by simpa [PExpr.eval, Fin.snoc] using defN_ex (defN_ex (defN_and
      (defN_eq (k := 3) (.var 0) (.add (.mul (.const m) (.var 1)) (.var 2)))
      (defN_lt (k := 3) (.var 2) (.const m)))))).ind ?_ ?_ a
  · rcases m_zero_or_succ m with rfl | ⟨c, rfl⟩
    · exact (hm rfl).elim
    · exact ⟨0, 0, by ring, c, by ring⟩
  · rintro b ⟨q, r, rfl, hr⟩
    rcases m_trichotomy (r + 1) m with hlt | heq | hgt
    · exact ⟨q, r + 1, by ring, hlt⟩
    · rcases m_zero_or_succ m with rfl | ⟨c, hc⟩
      · exact (hm rfl).elim
      · exact ⟨q + 1, 0, by rw [← heq]; ring, c, by rw [hc]; ring⟩
    · exfalso
      rcases (mLt_succ_iff m r).mp hgt with h | rfl
      · exact mLt_irrefl m (mLt_trans h hr)
      · exact mLt_irrefl m hr

lemma m_mod_unique {m q₁ r₁ q₂ r₂ : M} (he : m * q₁ + r₁ = m * q₂ + r₂)
    (h₁ : mLt r₁ m) (h₂ : mLt r₂ m) : r₁ = r₂ := by
  have bad : ∀ {qa ra qb rb : M}, m * qa + ra = m * qb + rb → mLt ra m → mLt qa qb → False := by
    rintro qa ra qb rb h hra ⟨d, rfl⟩
    have : m * qa + ra = m * qa + (m + (m * d + rb)) := by rw [h]; ring
    have era : ra = m + (m * d + rb) := m_add_left_cancel this
    exact (m_not_lt.mpr ⟨m * d + rb, era⟩) hra
  rcases m_trichotomy q₁ q₂ with h | rfl | h
  · exact (bad he h₁ h).elim
  · exact m_add_left_cancel he
  · exact (bad he.symm h₂ h).elim

def mModRel (m a r : M) : Prop := ∃ q : M, a = m * q + r ∧ mLt r m
def mBetaRel (c d i v : M) : Prop := mModRel ((i + 1) * d + 1) c v
def mCop (a b : M) : Prop := ∀ e : M, mDvd e a → mDvd e b → e = 1

lemma m_dvd_one {e : M} : mDvd e 1 → e = 1 := by
  rintro ⟨k, hk⟩
  rcases m_zero_or_succ k with rfl | ⟨k', rfl⟩
  · rw [mul_zero] at hk; exact (PAModel.succ_ne_zero (0 : M) (by rw [zero_add]; exact hk)).elim
  · rcases m_zero_or_succ e with rfl | ⟨e', rfl⟩
    · rw [zero_mul] at hk; exact (PAModel.succ_ne_zero (0 : M) (by rw [zero_add]; exact hk)).elim
    · have h1 : ((e' + 1) * k' + e') + 1 = 0 + 1 := by
        have : (e' + 1) * (k' + 1) = ((e' + 1) * k' + e') + 1 := by ring
        rw [← this, ← hk, zero_add]
      have he0 : e' = 0 := m_eq_zero_of_add (PAModel.succ_inj h1)
      rw [he0, zero_add]

lemma m_dvd_sub {e a b : M} : mDvd e a → mDvd e (a + b) → mDvd e b := by
  rintro ⟨k₁, rfl⟩ ⟨k₂, h⟩
  rcases m_trichotomy k₂ k₁ with ⟨d, rfl⟩ | rfl | ⟨d, rfl⟩
  · have : e * k₂ + (e * (d + 1) + b) = e * k₂ + 0 := by
      calc e * k₂ + (e * (d + 1) + b) = e * (k₂ + (d + 1)) + b := by ring
        _ = e * k₂ + 0 := by rw [h, add_zero]
    exact ⟨0, by rw [m_eq_zero_of_add (m_add_left_cancel this), mul_zero]⟩
  · have : e * k₂ + b = e * k₂ + 0 := by rw [h, add_zero]
    exact ⟨0, by rw [m_add_left_cancel this, mul_zero]⟩
  · have : e * k₁ + b = e * k₁ + e * (d + 1) := by rw [h]; ring
    exact ⟨d + 1, m_add_left_cancel this⟩

def IsBezout (a b g : M) : Prop :=
  mDvd g a ∧ mDvd g b ∧ (∀ e, mDvd e a → mDvd e b → mDvd e g) ∧
    ∃ u v : M, u * a = v * b + g ∨ v * b = u * a + g

lemma defN_bezout {k : ℕ} (ea eb : PExpr M k) :
    DefN (fun v => ∃ g : M, IsBezout (ea.eval v) (eb.eval v) g) := by
  let g1 : PExpr M (k + 1) := .var (Fin.last k)
  let e2 : PExpr M (k + 2) := .var (Fin.last (k + 1))
  let u2 : PExpr M (k + 3) := .var (Fin.last (k + 1)).castSucc
  let v3 : PExpr M (k + 3) := .var (Fin.last (k + 2))
  have hd : DefN (k := k) (fun w =>
      ∃ g : M, (mDvd g (ea.eval w) ∧ mDvd g (eb.eval w)) ∧
        (∀ e : M, mDvd e (ea.eval w) → mDvd e (eb.eval w) → mDvd e g) ∧
        ∃ u v : M, u * ea.eval w = v * eb.eval w + g ∨ v * eb.eval w = u * ea.eval w + g) := by
    have h1 := defN_and (defN_dvd g1 ea.wk) (defN_dvd g1 eb.wk)
    have h2 := defN_all (defN_imp (defN_dvd e2 ea.wk.wk)
      (defN_imp (defN_dvd e2 eb.wk.wk) (defN_dvd e2 g1.wk)))
    have h3 := defN_ex (defN_ex (defN_or
      (defN_eq (.mul u2 ea.wk.wk.wk) (.add (.mul v3 eb.wk.wk.wk) g1.wk.wk))
      (defN_eq (.mul v3 eb.wk.wk.wk) (.add (.mul u2 ea.wk.wk.wk) g1.wk.wk))))
    simpa [PExpr.eval, g1, e2, u2, v3] using defN_ex (defN_and h1 (defN_and h2 h3))
  simpa only [IsBezout, and_assoc] using hd

lemma m_bezout (a b : M) : ∃ g : M, IsBezout a b g := by
  suffices hs : ∀ s : M, ∀ x y : M, x + y = s → ∃ g, IsBezout x y g from hs (a + b) a b rfl
  have hdef : DefN (k := 1) (fun v => ∀ x y : M, x + y = v 0 → ∃ g, IsBezout x y g) := by
    simpa [PExpr.eval, Fin.snoc] using defN_all (defN_all (defN_imp
      (defN_eq (k := 3) (.add (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)) (.var ⟨0, by omega⟩))
      (defN_bezout (k := 3) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩))))
  refine DefN.strong_ind hdef fun s ih x y hxy => ?_
  rcases m_zero_or_succ x with rfl | ⟨x', rfl⟩
  · exact ⟨y, ⟨0, by ring⟩, ⟨1, by ring⟩, fun _ _ h => h, 0, 1, Or.inr (by ring)⟩
  · rcases m_zero_or_succ y with rfl | ⟨y', rfl⟩
    · exact ⟨x' + 1, ⟨1, by ring⟩, ⟨0, by ring⟩, fun _ h _ => h, 1, 0, Or.inl (by ring)⟩
    · rcases m_trichotomy (x' + 1) (y' + 1) with ⟨d, hd⟩ | heq | ⟨d, hd⟩
      · have hlt : mLt (y' + 1) s := ⟨x', by rw [← hxy]; ring⟩
        obtain ⟨g, hgx, hgd, huniv, u, v, hlin⟩ := ih (y' + 1) hlt (x' + 1) (d + 1) hd.symm
        have hgy : mDvd g (y' + 1) := by
          rcases hgx with ⟨k₁, e₁⟩; rcases hgd with ⟨k₂, e₂⟩
          exact ⟨k₁ + k₂, by rw [hd, e₁, e₂]; ring⟩
        refine ⟨g, hgx, hgy, fun e hex hey => huniv e hex (m_dvd_sub hex (hd ▸ hey)),
          u + v, v, ?_⟩
        exact hlin.imp (fun h => by rw [hd]; calc (u + v) * (x' + 1) = u * (x' + 1) + v * (x' + 1) := by ring
            _ = v * (x' + 1 + (d + 1)) + g := by rw [h]; ring)
          (fun h => by rw [hd]; calc v * (x' + 1 + (d + 1)) = v * (x' + 1) + v * (d + 1) := by ring
            _ = (u + v) * (x' + 1) + g := by rw [h]; ring)
      · exact ⟨x' + 1, ⟨1, by ring⟩, ⟨1, by rw [← heq]; ring⟩, fun _ h _ => h,
          1, 0, Or.inl (by ring)⟩
      · have hlt : mLt (x' + 1) s := ⟨y', hxy.symm⟩
        obtain ⟨g, hgd, hgy, huniv, u, v, hlin⟩ :=
          ih (x' + 1) hlt (d + 1) (y' + 1) (by rw [hd]; ring)
        have hgx : mDvd g (x' + 1) := by
          rcases hgd with ⟨k₁, e₁⟩; rcases hgy with ⟨k₂, e₂⟩
          exact ⟨k₁ + k₂, by rw [hd, e₁, e₂]; ring⟩
        refine ⟨g, hgx, hgy, fun e hex hey => huniv e (m_dvd_sub hey (hd ▸ hex)) hey,
          u, u + v, ?_⟩
        exact hlin.imp
          (fun h => by rw [hd]; calc u * (y' + 1 + (d + 1)) = u * (y' + 1) + u * (d + 1) := by ring
            _ = (u + v) * (y' + 1) + g := by rw [h]; ring)
          (fun h => by rw [hd]; calc (u + v) * (y' + 1) = u * (y' + 1) + v * (y' + 1) := by ring
            _ = u * (y' + 1 + (d + 1)) + g := by rw [h]; ring)

lemma m_cop_bezout {a b : M} (h : mCop a b) :
    ∃ u v : M, u * a = v * b + 1 ∨ v * b = u * a + 1 := by
  obtain ⟨g, ha, hb, _, u, v, hlin⟩ := m_bezout a b
  rw [h g ha hb] at hlin; exact ⟨u, v, hlin⟩

lemma m_gauss {a b c : M} (hc : mCop a b) (hd : mDvd a (b * c)) : mDvd a c := by
  rcases hd with ⟨k, hk⟩
  obtain ⟨u, v, h | h⟩ := m_cop_bezout hc
  · refine m_dvd_sub (a := a * (v * k)) ⟨v * k, rfl⟩ ⟨u * c, ?_⟩
    calc a * (v * k) + c = v * (b * c) + c := by rw [hk]; ring
      _ = (v * b + 1) * c := by ring
      _ = a * (u * c) := by rw [← h]; ring
  · refine m_dvd_sub (a := a * (u * c)) ⟨u * c, rfl⟩ ⟨v * k, ?_⟩
    calc a * (u * c) + c = (u * a + 1) * c := by ring
      _ = v * (b * c) := by rw [← h]; ring
      _ = a * (v * k) := by rw [hk]; ring

lemma m_cop_mul {a b m : M} (ha : mCop a m) (hb : mCop b m) : mCop (a * b) m := by
  intro e heab hem
  have hca : mCop e a := fun d hde hda =>
    ha d hda (let ⟨k₁, e₁⟩ := hde; let ⟨k₂, e₂⟩ := hem; ⟨k₁ * k₂, by rw [e₂, e₁]; ring⟩)
  exact hb e (m_gauss hca heab) hem

lemma m_crt_aux {m₁ m₂ r₁ r₂ u v : M} (huv : u * m₁ = v * m₂ + 1)
    (hr₁ : mLt r₁ m₁) (hr₂ : mLt r₂ m₂) : ∃ x : M, mModRel m₁ x r₁ ∧ mModRel m₂ x r₂ := by
  have hm₁ : m₁ ≠ 0 := fun e => mNot_lt_zero r₁ (e ▸ hr₁)
  have hm₂ : m₂ ≠ 0 := fun e => mNot_lt_zero r₂ (e ▸ hr₂)
  rcases m_trichotomy m₁ 1 with h0 | rfl | hm₁_gt
  · rcases (mLt_succ_iff m₁ 0).mp (by simpa [zero_add] using h0) with h | rfl
    · exact (mNot_lt_zero m₁ h).elim
    · exact (hm₁ rfl).elim
  · rcases (mLt_succ_iff r₁ 0).mp (by simpa [zero_add] using hr₁) with h | rfl
    · exact (mNot_lt_zero r₁ h).elim
    · exact ⟨r₂, ⟨r₂, by ring, hr₁⟩, ⟨0, by ring, hr₂⟩⟩
  · obtain ⟨q, v', rfl, hv'⟩ := m_div_mod v hm₁
    rcases hv' with ⟨d₀, hd₀⟩
    set d := d₀ + 1
    have hkey : d * m₂ + u * m₁ = m₁ * ((q + 1) * m₂) + 1 := by
      calc d * m₂ + u * m₁ = d * m₂ + ((m₁ * q + v') * m₂ + 1) := by rw [huv]
        _ = (v' + d) * m₂ + m₁ * q * m₂ + 1 := by ring
        _ = m₁ * ((q + 1) * m₂) + 1 := by rw [← hd₀]; ring
    have hule : mLe u ((q + 1) * m₂) := by
      rw [← m_not_lt]; rintro ⟨k, hk⟩
      have hbad : m₁ * ((q + 1) * m₂) + (d * m₂ + m₁ * (k + 1)) = m₁ * ((q + 1) * m₂) + 1 := by
        calc m₁ * ((q + 1) * m₂) + (d * m₂ + m₁ * (k + 1))
            = d * m₂ + ((q + 1) * m₂ + (k + 1)) * m₁ := by ring
          _ = m₁ * ((q + 1) * m₂) + 1 := by rw [← hk, hkey]
      have h1 : d * m₂ + m₁ * (k + 1) = 1 := m_add_left_cancel hbad
      rcases hm₁_gt with ⟨m₀, rfl⟩
      rcases m_zero_or_succ m₂ with rfl | ⟨m₂', rfl⟩
      · exact hm₂ rfl
      · have : (d₀ * (m₂' + 1) + m₂' + (1 + (m₀ + 1)) * k + m₀ + 1 + 1) + 1 = 0 + 1 := by
          calc (d₀ * (m₂' + 1) + m₂' + (1 + (m₀ + 1)) * k + m₀ + 1 + 1) + 1
              = d * (m₂' + 1) + (1 + (m₀ + 1)) * (k + 1) := by dsimp [d]; ring
            _ = 0 + 1 := by rw [h1, zero_add]
        exact PAModel.succ_ne_zero _ (PAModel.succ_inj this)
    rcases hule with ⟨w, hw⟩
    have hdm : d * m₂ = m₁ * w + 1 := m_add_left_cancel (a := u * m₁) <| by
      calc u * m₁ + d * m₂ = m₁ * (u + w) + 1 := by rw [← hw, ← hkey]; ring
        _ = u * m₁ + (m₁ * w + 1) := by ring
    refine ⟨r₁ * (d * m₂) + r₂ * (u * m₁), ?_, ?_⟩
    · exact ⟨r₁ * w + r₂ * u, by rw [hdm]; ring, hr₁⟩
    · exact ⟨r₁ * d + r₂ * (m₁ * q + v'), by rw [huv]; ring, hr₂⟩

lemma m_crt {m₁ m₂ r₁ r₂ : M} (hc : mCop m₁ m₂) (hr₁ : mLt r₁ m₁) (hr₂ : mLt r₂ m₂) :
    ∃ x : M, mModRel m₁ x r₁ ∧ mModRel m₂ x r₂ := by
  obtain ⟨u, v, h | h⟩ := m_cop_bezout hc
  · exact m_crt_aux h hr₁ hr₂
  · obtain ⟨x, h2, h1⟩ := m_crt_aux h hr₂ hr₁; exact ⟨x, h1, h2⟩

lemma defN_modRel {k : ℕ} (em ea er : PExpr M k) :
    DefN (fun v => mModRel (em.eval v) (ea.eval v) (er.eval v)) := by
  simpa [mModRel, PExpr.eval] using defN_ex (defN_and
    (defN_eq ea.wk (.add (.mul em.wk (.var (Fin.last k))) er.wk))
    (defN_lt er.wk em.wk))

lemma defN_betaRel {k : ℕ} (ec ed ei ev : PExpr M k) :
    DefN (fun v => mBetaRel (ec.eval v) (ed.eval v) (ei.eval v) (ev.eval v)) :=
  defN_modRel (.add (.mul (.add ei (.const (1 : M))) ed) (.const (1 : M))) ec ev

lemma defN_cop {k : ℕ} (ea eb : PExpr M k) : DefN (fun v => mCop (ea.eval v) (eb.eval v)) := by
  let e : PExpr M (k + 1) := .var (Fin.last k)
  simpa [mCop, PExpr.eval, e] using defN_all (defN_imp (defN_dvd e ea.wk)
    (defN_imp (defN_dvd e eb.wk) (defN_eq e (.const (1 : M)))))

lemma m_beta_unique {c d i v₁ v₂ : M} : mBetaRel c d i v₁ → mBetaRel c d i v₂ → v₁ = v₂ := by
  rintro ⟨q₁, e₁, h₁⟩ ⟨q₂, e₂, h₂⟩; exact m_mod_unique (e₁.symm.trans e₂) h₁ h₂

lemma m_beta_total (c d i : M) : ∃ v : M, mBetaRel c d i v := by
  obtain ⟨q, r, he, hr⟩ := m_div_mod c (PAModel.succ_ne_zero ((i + 1) * d))
  exact ⟨r, q, he, hr⟩

lemma m_beta_single (a : M) : mBetaRel a (a + 1) 0 a := by
  exact ⟨0, by ring, 1, by ring⟩

/-- Extending any `β`-sequence of length `n` by one new entry `a` at index `n` inside `M`. -/
lemma m_beta_snoc (n c d a : M) :
    ∃ c' d' : M, (∀ i, mLt i n → ∀ v, mBetaRel c d i v → mBetaRel c' d' i v) ∧
      mBetaRel c' d' n a := by
  have hL : ∃ L : M, L ≠ 0 ∧ ∀ k, mLt k n → mDvd (k + 1) L := by
    refine (def1_of_defN (P := fun x => ∃ L : M, L ≠ 0 ∧ ∀ k, mLt k x → mDvd (k + 1) L)
      (by simpa [PExpr.eval, Fin.snoc] using
        defN_ex (defN_and (defN_not (defN_eq (k := 2) (.var ⟨1, by omega⟩) (.const (0 : M))))
          (defN_all (defN_imp (defN_lt (k := 3) (.var ⟨2, by omega⟩) (.var ⟨0, by omega⟩))
            (defN_dvd (k := 3) (.add (.var ⟨2, by omega⟩) (.const (1 : M))) (.var ⟨1, by omega⟩))))))).ind ?_ ?_ n
    · exact ⟨1, by simpa [zero_add] using PAModel.succ_ne_zero (0 : M),
        fun k hk => (mNot_lt_zero k hk).elim⟩
    · rintro m ⟨L, hL0, hdvd⟩
      refine ⟨L * (m + 1), ?_, fun k hk => ?_⟩
      · intro h0
        rw [mul_add, mul_one] at h0
        exact hL0 (m_eq_zero_of_add h0)
      · rcases (mLt_succ_iff k m).mp hk with hlt | rfl
        · rcases hdvd k hlt with ⟨t, rfl⟩; exact ⟨t * (m + 1), by ring⟩
        · exact ⟨L, by ring⟩
  obtain ⟨L, hL0, hLdvd⟩ := hL
  rcases m_zero_or_succ L with rfl | ⟨L₀, rfl⟩
  · exact (hL0 rfl).elim
  let D : M := (L₀ + 1) * (c + 1 + (a + 1))
  have hval_lt : ∀ i v, mBetaRel c d i v → mLt v ((i + 1) * D + 1) := by
    rintro i v ⟨q, he, _⟩
    exact ⟨L₀ * (c + 1 + (a + 1)) + i * D + (a + 1) + ((i + 1) * d + 1) * q + 1, by
      dsimp only [D]; rw [he]; ring⟩
  have ha_lt : mLt a ((n + 1) * D + 1) :=
    ⟨L₀ * (c + 1 + (a + 1)) + n * D + (c + 1) + 1, by dsimp only [D]; ring⟩
  have hmod_cop : ∀ i j, mLt i j → mLe j n → mCop ((i + 1) * D + 1) ((j + 1) * D + 1) := by
    rintro i j ⟨k, rfl⟩ ⟨r, hr⟩ e h1 h2
    have hdiff : mDvd e ((k + 1) * D) :=
      m_dvd_sub h1 (by convert h2 using 1; ring)
    have hceD : mCop e D := fun g hge hgD => by
      have hg1 : mDvd g ((i + 1) * D + 1) :=
        let ⟨t₁, e₁⟩ := hge; let ⟨t₂, e₂⟩ := h1; ⟨t₁ * t₂, by rw [e₂, e₁]; ring⟩
      have hgiD : mDvd g ((i + 1) * D) :=
        let ⟨t, et⟩ := hgD; ⟨t * (i + 1), by rw [et]; ring⟩
      exact m_dvd_one (m_dvd_sub hgiD hg1)
    have hek : mDvd e (k + 1) := m_gauss hceD (by rwa [mul_comm])
    have hkn : mLt k n := ⟨i + r, by rw [hr]; ring⟩
    rcases hLdvd k hkn with ⟨t₁, ht₁⟩
    rcases hek with ⟨t₂, ht₂⟩
    have heD : mDvd e ((i + 1) * D) :=
      ⟨t₂ * t₁ * (c + 1 + (a + 1)) * (i + 1), by dsimp only [D]; rw [ht₁, ht₂]; ring⟩
    exact m_dvd_one (m_dvd_sub heD h1)
  let stepInv (m : M) : Prop := mLe m n →
    ∃ cm pm : M, pm ≠ 0 ∧
      (∀ i, mLt i m → mDvd ((i + 1) * D + 1) pm) ∧
      (∀ j, mLe m j → mLe j n → mCop pm ((j + 1) * D + 1)) ∧
      (∀ i, mLt i m → ∀ v, mBetaRel c d i v → mBetaRel cm D i v)
  have hdef : Def1 stepInv := by
    let pMod (e : PExpr M 4) : PExpr M 4 :=
      .add (.mul (.add e (.const (1 : M))) (.const D)) (.const (1 : M))
    have h0 := defN_not (defN_eq (k := 3) (.var ⟨2, by omega⟩) (.const (0 : M)))
    have h1 := defN_all (defN_imp (defN_lt (k := 4) (.var ⟨3, by omega⟩) (.var ⟨0, by omega⟩))
      (defN_dvd (pMod (.var ⟨3, by omega⟩)) (.var ⟨2, by omega⟩)))
    have h2 := defN_all (defN_imp (defN_le (k := 4) (.var ⟨0, by omega⟩) (.var ⟨3, by omega⟩))
      (defN_imp (defN_le (.var ⟨3, by omega⟩) (.const n)) (defN_cop (.var ⟨2, by omega⟩) (pMod (.var ⟨3, by omega⟩)))))
    have h3 := defN_all (defN_imp (defN_lt (k := 4) (.var ⟨3, by omega⟩) (.var ⟨0, by omega⟩))
      (defN_all (defN_imp (defN_betaRel (k := 5) (.const c) (.const d) (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩))
        (defN_betaRel (.var ⟨1, by omega⟩) (.const D) (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩)))))
    have hall0 := defN_imp (defN_le (k := 1) (.var 0) (.const n))
      (defN_ex (defN_ex (defN_and h0 (defN_and h1 (defN_and h2 h3)))))
    exact def1_of_defN (P := stepInv) (by simpa [stepInv, PExpr.eval, pMod, Fin.snoc] using hall0)
  have hall : ∀ m, stepInv m := hdef.ind
    (fun _ => ⟨0, 1, by simpa [zero_add] using PAModel.succ_ne_zero (0 : M),
      fun _ h => (mNot_lt_zero _ h).elim,
      fun _ _ _ e h1 _ => m_dvd_one h1,
      fun _ h => (mNot_lt_zero _ h).elim⟩)
    (fun m ih hmn => by
      rcases hmn with ⟨r, hr⟩
      obtain ⟨cm, pm, hpm0, hdvd, hcop, hprev⟩ := ih ⟨r + 1, by rw [hr]; ring⟩
      obtain ⟨vm, hvm⟩ := m_beta_total c d m
      obtain ⟨qm, rm, hcm_eq, hrm⟩ := m_div_mod cm hpm0
      have hm_le : mLe m n := ⟨r + 1, by rw [hr]; ring⟩
      obtain ⟨cm', ⟨q₁, he₁, _⟩, hbm⟩ :=
        m_crt (hcop m ⟨0, by ring⟩ hm_le) hrm (hval_lt m vm hvm)
      refine ⟨cm', pm * ((m + 1) * D + 1), ?_, ?_, ?_, ?_⟩
      · intro h0; rw [mul_add, mul_one] at h0; exact hpm0 (m_eq_zero_of_add h0)
      · intro i hi
        rcases (mLt_succ_iff i m).mp hi with hlt | rfl
        · rcases hdvd i hlt with ⟨t, rfl⟩; exact ⟨t * ((m + 1) * D + 1), by ring⟩
        · exact ⟨pm, by ring⟩
      · intro j hmj hjn
        refine m_cop_mul (hcop j (let ⟨t, et⟩ := hmj; ⟨t + 1, by rw [et]; ring⟩) hjn) ?_
        exact hmod_cop m j (let ⟨t, et⟩ := hmj; ⟨t, by rw [et]; ring⟩) hjn
      · intro i hi v hv
        rcases (mLt_succ_iff i m).mp hi with hlt | rfl
        · rcases hdvd i hlt with ⟨t, hpm_t⟩
          rcases hprev i hlt v hv with ⟨qi, hci, hvi⟩
          -- `cm' = pm * q₁ + rm` and `cm = pm * qm + rm` and `cm = mi * qi + v`:
          -- Show `cm' % mi = v` using `m_beta_total` + congruence mod `mi`.
          obtain ⟨q', v', hcm', hv'⟩ := m_div_mod cm' (PAModel.succ_ne_zero _)
          have hsame : v' = v := by
            set mi := (i + 1) * D + 1
            have : mi * (q' + t * qm) + v' = mi * (qi + t * q₁) + v := by
              calc mi * (q' + t * qm) + v' = cm' + pm * qm := by rw [hpm_t, hcm']; ring
                _ = pm * q₁ + cm := by rw [he₁, hcm_eq]; ring
                _ = mi * (qi + t * q₁) + v := by rw [hpm_t, hci]; ring
            exact m_mod_unique this hv' hvi
          exact ⟨q', hsame ▸ hcm', hvi⟩
        · rwa [m_beta_unique hv hvm])
  obtain ⟨cn, pn, hpn0, hdvd, hcop, hprev⟩ := hall n ⟨0, by ring⟩
  obtain ⟨qn, rn, hcn_eq, hrn⟩ := m_div_mod cn hpn0
  obtain ⟨c', ⟨q₁, he₁, _⟩, hbn⟩ := m_crt (hcop n ⟨0, by ring⟩ ⟨0, by ring⟩) hrn ha_lt
  refine ⟨c', D, fun i hi v hv => ?_, hbn⟩
  rcases hdvd i hi with ⟨t, hpn_t⟩
  rcases hprev i hi v hv with ⟨qi, hci, hvi⟩
  obtain ⟨q', v', hc', hv'⟩ := m_div_mod c' (PAModel.succ_ne_zero _)
  have hsame : v' = v := by
    set mi := (i + 1) * D + 1
    have : mi * (q' + t * qn) + v' = mi * (qi + t * q₁) + v := by
      calc mi * (q' + t * qn) + v' = c' + pn * qn := by rw [hpn_t, hc']; ring
        _ = pn * q₁ + cn := by rw [he₁, hcn_eq]; ring
        _ = mi * (qi + t * q₁) + v := by rw [hpn_t, hci]; ring
    exact m_mod_unique this hv' hvi
  exact ⟨q', hsame ▸ hc', hvi⟩

/-- Concatenating two `β`-sequences of lengths `n₁` and `n₂` inside any `PAModel M`. -/
lemma m_beta_append (n₁ c₁ d₁ n₂ c₂ d₂ : M) :
    ∃ c d : M,
      (∀ i, mLt i n₁ → ∀ v, mBetaRel c₁ d₁ i v → mBetaRel c d i v) ∧
      (∀ j, mLt j n₂ → ∀ v, mBetaRel c₂ d₂ j v → mBetaRel c d (n₁ + j) v) := by
  have hdef : Def1 (fun m : M => ∃ c d : M,
      (∀ i, mLt i n₁ → ∀ v, mBetaRel c₁ d₁ i v → mBetaRel c d i v) ∧
      (∀ j, mLt j m → ∀ v, mBetaRel c₂ d₂ j v → mBetaRel c d (n₁ + j) v)) := by
    have h1 := defN_all (defN_imp (defN_lt (k := 4) (.var ⟨3, by omega⟩) (.const n₁))
      (defN_all (defN_imp (defN_betaRel (k := 5) (.const c₁) (.const d₁) (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩))
        (defN_betaRel (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩)))))
    have h2 := defN_all (defN_imp (defN_lt (k := 4) (.var ⟨3, by omega⟩) (.var ⟨0, by omega⟩))
      (defN_all (defN_imp (defN_betaRel (k := 5) (.const c₂) (.const d₂) (.var ⟨3, by omega⟩) (.var ⟨4, by omega⟩))
        (defN_betaRel (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) (.add (.const n₁) (.var ⟨3, by omega⟩)) (.var ⟨4, by omega⟩)))))
    exact def1_of_defN (by simpa [PExpr.eval, Fin.snoc] using defN_ex (defN_ex (defN_and h1 h2)))
  refine hdef.ind ⟨c₁, d₁, fun _ _ _ h => h, fun _ h => (mNot_lt_zero _ h).elim⟩ (fun m ih => ?_) n₂
  obtain ⟨c, d, h1, h2⟩ := ih
  obtain ⟨vm, hvm⟩ := m_beta_total c₂ d₂ m
  obtain ⟨c', d', hkeep, hlast⟩ := m_beta_snoc (n₁ + m) c d vm
  refine ⟨c', d', fun i ⟨k, hk⟩ v hv => hkeep i ⟨k + m, by rw [hk]; ring⟩ v (h1 i ⟨k, hk⟩ v hv),
    fun j hj v hv => ?_⟩
  rcases (mLt_succ_iff j m).mp hj with ⟨k, hk⟩ | rfl
  · exact hkeep (n₁ + j) ⟨k, by rw [hk]; ring⟩ v (h2 j ⟨k, hk⟩ v hv)
  · rwa [m_beta_unique hv hvm]

end InModel

/-! ### Pairing and numeral embedding in an arbitrary `PAModel M` -/

def mOfNat {M : Type} [PAModel M] : ℕ → M
  | 0 => 0
  | n + 1 => mOfNat n + 1

section ArithInModel

variable {M : Type} [PAModel M]

@[simp] lemma evalT_numeral (env : ℕ → M) (n : ℕ) : evalT env (numeral n) = mOfNat n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (· + 1) ih

@[simp] lemma mOfNat_nat (n : ℕ) : mOfNat (M := ℕ) n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (· + 1) ih

lemma mOfNat_injective : Function.Injective (mOfNat (M := M)) := by
  intro a; induction a with
  | zero =>
    intro b h; cases b with
    | zero => rfl
    | succ b => exact (PAModel.succ_ne_zero _ h.symm).elim
  | succ a ih =>
    intro b h; cases b with
    | zero => exact (PAModel.succ_ne_zero _ h).elim
    | succ b => exact congrArg Nat.succ (ih (PAModel.succ_inj h))

@[simp] lemma mOfNat_eq_iff {a b : ℕ} : (mOfNat a : M) = mOfNat b ↔ a = b :=
  ⟨fun h => mOfNat_injective h, congrArg _⟩

lemma mOfNat_add (a b : ℕ) : (mOfNat (a + b) : M) = mOfNat a + mOfNat b := by
  induction b with
  | zero => simp [mOfNat]
  | succ b ih => rw [Nat.add_succ]; change mOfNat (a + b) + 1 = mOfNat a + (mOfNat b + 1); rw [ih]; ring

lemma mOfNat_mul (a b : ℕ) : (mOfNat (a * b) : M) = mOfNat a * mOfNat b := by
  induction b with
  | zero => simp [mOfNat]
  | succ b ih => rw [Nat.mul_succ, mOfNat_add, ih]; change _ = mOfNat a * (mOfNat b + 1); ring

@[simp] lemma mOfNat_zero : (mOfNat 0 : M) = 0 := rfl
lemma mOfNat_one : (mOfNat 1 : M) = 1 := zero_add 1

lemma mLt_mOfNat_iff {a b : ℕ} : mLt (mOfNat a : M) (mOfNat b) ↔ a < b := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hge
    have hle : mLe (mOfNat b : M) (mOfNat a) :=
      ⟨mOfNat (a - b), by rw [← mOfNat_add, show b + (a - b) = a by omega]⟩
    exact m_not_lt.mpr hle h
  · exact ⟨mOfNat (b - a - 1), by
      calc (mOfNat b : M) = mOfNat (a + (b - a - 1 + 1)) := congrArg mOfNat (by omega)
        _ = mOfNat a + (mOfNat (b - a - 1) + mOfNat 1) := by rw [mOfNat_add, mOfNat_add]
        _ = mOfNat a + (mOfNat (b - a - 1) + 1) := by rw [mOfNat_one]⟩

lemma mLe_mOfNat_iff {a b : ℕ} : mLe (mOfNat a : M) (mOfNat b) ↔ a ≤ b := by
  rw [← m_not_lt, mLt_mOfNat_iff]; omega

lemma mLt_of_mOfNat {a : M} : ∀ n : ℕ, mLt a (mOfNat n) → ∃ k < n, a = mOfNat k
  | 0, h => (mNot_lt_zero a h).elim
  | n + 1, h => by
    rcases (mLt_succ_iff a (mOfNat n)).mp h with hlt | rfl
    · obtain ⟨k, hk, rfl⟩ := mLt_of_mOfNat n hlt; exact ⟨k, by omega, rfl⟩
    · exact ⟨n, by omega, rfl⟩

lemma mLt_add_of_pos {a b : M} : mLt a (a + (b + 1)) := ⟨b, rfl⟩
lemma mLe_add_right (a b : M) : mLe a (a + b) := ⟨b, rfl⟩
lemma mLe_trans {a b c : M} : mLe a b → mLe b c → mLe a c := by
  rintro ⟨d₁, rfl⟩ ⟨d₂, rfl⟩; exact ⟨d₁ + d₂, by ring⟩
lemma mLt_of_le_of_lt {a b c : M} : mLe a b → mLt b c → mLt a c := by
  rintro ⟨d₁, rfl⟩ ⟨d₂, rfl⟩; exact ⟨d₁ + d₂, by ring⟩
lemma mLt_of_lt_of_le {a b c : M} : mLt a b → mLe b c → mLt a c := by
  rintro ⟨d₁, rfl⟩ ⟨d₂, rfl⟩; exact ⟨d₁ + d₂, by ring⟩

noncomputable def mPair (a b : M) : M := by
  classical exact if mLt a b then b * b + a else a * a + a + b

lemma mPair_spec (a b p : M) :
    p = mPair a b ↔ (mLt a b ∧ p = b * b + a) ∨ (mLe b a ∧ p = a * a + a + b) := by
  classical
  dsimp only [mPair]
  by_cases h : mLt a b
  · have hnl : ¬ mLe b a := fun hl => m_not_lt.mpr hl h
    simp [h, hnl]
  · simp [h, m_not_lt.mp h]

lemma mPair_ofNat (a b : ℕ) : mPair (mOfNat a : M) (mOfNat b) = mOfNat (Nat.pair a b) := by
  classical
  dsimp only [mPair, Nat.pair]
  simp only [mLt_mOfNat_iff]
  split_ifs <;> simp [mOfNat_add, mOfNat_mul]

@[simp] lemma mPair_nat (a b : ℕ) : mPair (M := ℕ) a b = Nat.pair a b := by
  simpa using mPair_ofNat (M := ℕ) a b

lemma mPair_bounds (a b : M) :
    ∃ s : M, ((mLt a b ∧ s = b) ∨ (mLe b a ∧ s = a)) ∧
      mLe (s * s) (mPair a b) ∧ mLt (mPair a b) ((s + 1) * (s + 1)) := by
  classical
  by_cases h : mLt a b
  · refine ⟨b, Or.inl ⟨h, rfl⟩, ?_, ?_⟩
    · simp only [mPair, if_pos h]; exact ⟨a, rfl⟩
    · simp only [mPair, if_pos h]; rcases h with ⟨d, rfl⟩; exact ⟨a + d + d + 2, by ring⟩
  · have hl : mLe b a := m_not_lt.mp h
    refine ⟨a, Or.inr ⟨hl, rfl⟩, ?_, ?_⟩
    · simp only [mPair, if_neg h]; exact ⟨a + b, by ring⟩
    · simp only [mPair, if_neg h]; rcases hl with ⟨d, rfl⟩; exact ⟨d, by ring⟩

lemma mPair_inj {a₁ b₁ a₂ b₂ : M} (h : mPair a₁ b₁ = mPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  obtain ⟨s₁, hs₁, hlo₁, hhi₁⟩ := mPair_bounds a₁ b₁
  obtain ⟨s₂, hs₂, hlo₂, hhi₂⟩ := mPair_bounds a₂ b₂
  have hsq : ∀ x y : M, mLt x y → mLe ((x + 1) * (x + 1)) (y * y) := by
    rintro x y ⟨d, rfl⟩; exact ⟨d * d + 2 * (x + 1) * d, by ring⟩
  have hs : s₁ = s₂ := by
    rcases m_trichotomy s₁ s₂ with hlt | heq | hlt
    · exfalso; exact mLt_irrefl (mPair a₁ b₁)
        (mLt_of_lt_of_le hhi₁ (mLe_trans (hsq _ _ hlt) (h ▸ hlo₂)))
    · exact heq
    · exfalso; exact mLt_irrefl (mPair a₂ b₂)
        (mLt_of_lt_of_le hhi₂ (mLe_trans (hsq _ _ hlt) (h.symm ▸ hlo₁)))
  subst hs
  rcases hs₁ with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hs₂ with ⟨h2, e2⟩ | ⟨h2, e2⟩
  · have hb : b₁ = b₂ := e1.symm.trans e2; subst hb
    simp only [mPair, if_pos h1, if_pos h2] at h
    exact ⟨m_add_left_cancel h, rfl⟩
  · exfalso; have hba : b₁ = a₂ := e1.symm.trans e2; subst hba
    simp only [mPair, if_pos h1, if_neg (m_not_lt.mpr h2)] at h
    have h' : b₁ * b₁ + a₁ = b₁ * b₁ + (b₁ + b₂) := by convert h using 1; ring
    exact m_not_lt.mpr ⟨b₂, m_add_left_cancel h'⟩ h1
  · exfalso; have hab : a₁ = b₂ := e1.symm.trans e2; subst hab
    simp only [mPair, if_neg (m_not_lt.mpr h1), if_pos h2] at h
    have h' : a₁ * a₁ + (a₁ + b₁) = a₁ * a₁ + a₂ := by convert h using 1; ring
    exact m_not_lt.mpr ⟨b₁, (m_add_left_cancel h').symm⟩ h2
  · have ha : a₁ = a₂ := e1.symm.trans e2; subst ha
    simp only [mPair, if_neg (m_not_lt.mpr h1), if_neg (m_not_lt.mpr h2)] at h
    have h' : (a₁ * a₁ + a₁) + b₁ = (a₁ * a₁ + a₁) + b₂ := by convert h using 1
    exact ⟨rfl, m_add_left_cancel h'⟩

/-! ### Syntax code constructors in `M` -/

noncomputable def mVarC (x : M) : M := mPair (mOfNat 0) x
noncomputable def mZeroC : M := mOfNat Term.zero.code
noncomputable def mSuccC (t : M) : M := mPair (mOfNat 2) t
noncomputable def mAddC (a b : M) : M := mPair (mOfNat 3) (mPair a b)
noncomputable def mMulC (a b : M) : M := mPair (mOfNat 4) (mPair a b)

noncomputable def mBotC : M := mOfNat Formula.bot.code
noncomputable def mEqC (a b : M) : M := mPair (mOfNat 1) (mPair a b)
noncomputable def mImpC (a b : M) : M := mPair (mOfNat 2) (mPair a b)
noncomputable def mAllC (x a : M) : M := mPair (mOfNat 3) (mPair x a)
noncomputable def mNegC (a : M) : M := mImpC a mBotC
noncomputable def mAndC (a b : M) : M := mNegC (mImpC a (mNegC b))
noncomputable def mIffC (a b : M) : M := mAndC (mImpC a b) (mImpC b a)
noncomputable def mOrC (a b : M) : M := mImpC (mNegC a) b
noncomputable def mExC (x a : M) : M := mNegC (mAllC x (mNegC a))

lemma mZeroC_eq : (mZeroC : M) = mPair (mOfNat 1) (mOfNat 0) := (mPair_ofNat 1 0).symm
lemma mBotC_eq : (mBotC : M) = mPair (mOfNat 0) (mOfNat 0) := (mPair_ofNat 0 0).symm

lemma mVarC_ofNat (x : ℕ) : (mVarC (mOfNat x) : M) = mOfNat (Term.var x).code := mPair_ofNat 0 x
lemma mSuccC_ofNat (t : Term) : (mSuccC (mOfNat t.code) : M) = mOfNat t.succ.code :=
  mPair_ofNat 2 t.code
lemma mAddC_ofNat (a b : Term) :
    (mAddC (mOfNat a.code) (mOfNat b.code) : M) = mOfNat (a.add b).code := by
  dsimp [mAddC, Term.code]; rw [mPair_ofNat, mPair_ofNat]
lemma mMulC_ofNat (a b : Term) :
    (mMulC (mOfNat a.code) (mOfNat b.code) : M) = mOfNat (a.mul b).code := by
  dsimp [mMulC, Term.code]; rw [mPair_ofNat, mPair_ofNat]
lemma mEqC_ofNat (a b : Term) :
    (mEqC (mOfNat a.code) (mOfNat b.code) : M) = mOfNat (Formula.eq a b).code := by
  dsimp [mEqC, Formula.code]; rw [mPair_ofNat, mPair_ofNat]
lemma mImpC_ofNat (a b : Formula) :
    (mImpC (mOfNat a.code) (mOfNat b.code) : M) = mOfNat (a.imp b).code := by
  dsimp [mImpC, Formula.code]; rw [mPair_ofNat, mPair_ofNat]
lemma mAllC_ofNat (x : ℕ) (a : Formula) :
    (mAllC (mOfNat x) (mOfNat a.code) : M) = mOfNat (Formula.all x a).code := by
  dsimp [mAllC, Formula.code]; rw [mPair_ofNat, mPair_ofNat]
lemma mNegC_ofNat (a : Formula) : (mNegC (mOfNat a.code) : M) = mOfNat a.neg.code :=
  mImpC_ofNat a .bot
lemma mAndC_ofNat (a b : Formula) :
    (mAndC (mOfNat a.code) (mOfNat b.code) : M) = mOfNat (a.and b).code := by
  dsimp [mAndC, Formula.and]; rw [mNegC_ofNat, mImpC_ofNat, mNegC_ofNat]
lemma mIffC_ofNat (a b : Formula) :
    (mIffC (mOfNat a.code) (mOfNat b.code) : M) = mOfNat (a.iff b).code := by
  dsimp [mIffC, Formula.iff]; rw [mImpC_ofNat, mImpC_ofNat, mAndC_ofNat]
lemma mOrC_ofNat (a b : Formula) :
    (mOrC (mOfNat a.code) (mOfNat b.code) : M) = mOfNat (fOr a b).code := by
  dsimp [mOrC, fOr]; rw [mNegC_ofNat, mImpC_ofNat]
lemma mExC_ofNat (x : ℕ) (a : Formula) :
    (mExC (mOfNat x) (mOfNat a.code) : M) = mOfNat (fEx x a).code := by
  dsimp [mExC, fEx]; rw [mNegC_ofNat, mAllC_ofNat, mNegC_ofNat]

end ArithInModel

/-! ### Positive `Σ₁` formula DSL (collision-free arithmetization + uniform `Σ₁`-completeness) -/

inductive TExpr (k : ℕ) : Type
  | var : Fin k → TExpr k
  | nat : ℕ → TExpr k
  | add : TExpr k → TExpr k → TExpr k
  | mul : TExpr k → TExpr k → TExpr k

def TExpr.wk {k : ℕ} : TExpr k → TExpr (k + 1)
  | .var i => .var i.castSucc
  | .nat n => .nat n
  | .add a b => .add a.wk b.wk
  | .mul a b => .mul a.wk b.wk

def TExpr.map {j k : ℕ} (f : Fin j → TExpr k) : TExpr j → TExpr k
  | .var i => f i
  | .nat n => .nat n
  | .add a b => .add (a.map f) (b.map f)
  | .mul a b => .mul (a.map f) (b.map f)

def TExpr.eval {M : Type} [PAModel M] {k : ℕ} (v : Fin k → M) : TExpr k → M
  | .var i => v i
  | .nat n => mOfNat n
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

def TExpr.toT (base : ℕ) {k : ℕ} : TExpr k → Term
  | .var i => .var (base + i.1)
  | .nat n => numeral n
  | .add a b => .add (a.toT base) (b.toT base)
  | .mul a b => .mul (a.toT base) (b.toT base)

inductive S1 : ℕ → Type
  | eq {k : ℕ} : TExpr k → TExpr k → S1 k
  | and {k : ℕ} : S1 k → S1 k → S1 k
  | or {k : ℕ} : S1 k → S1 k → S1 k
  | ex {k : ℕ} : S1 (k + 1) → S1 k
  | ball {k : ℕ} : TExpr k → S1 (k + 1) → S1 k

def S1.map {j k : ℕ} (f : Fin j → TExpr k) : S1 j → S1 k
  | .eq a b => .eq (a.map f) (b.map f)
  | .and p q => .and (p.map f) (q.map f)
  | .or p q => .or (p.map f) (q.map f)
  | .ex p => .ex (p.map (Fin.snoc (fun i => (f i).wk) (.var (Fin.last k))))
  | .ball t p => .ball (t.map f) (p.map (Fin.snoc (fun i => (f i).wk) (.var (Fin.last k))))

def S1.eval {M : Type} [PAModel M] : {k : ℕ} → S1 k → (Fin k → M) → Prop
  | _, .eq a b, v => a.eval v = b.eval v
  | _, .and p q, v => p.eval v ∧ q.eval v
  | _, .or p q, v => p.eval v ∨ q.eval v
  | _, .ex p, v => ∃ a : M, p.eval (Fin.snoc v a)
  | _, .ball t p, v => ∀ a : M, mLt a (t.eval v) → p.eval (Fin.snoc v a)

def S1.toF (base : ℕ) : {k : ℕ} → S1 k → Formula
  | _, .eq a b => .eq (a.toT base) (b.toT base)
  | _, .and p q => (p.toF base).and (q.toF base)
  | _, .or p q => fOr (p.toF base) (q.toF base)
  | k, .ex p => fEx (base + k) (p.toF base)
  | k, .ball t p =>
    .all (base + k) ((fEx (base + k + 1)
      (.eq (t.toT base) (.add (.var (base + k)) (.succ (.var (base + k + 1)))))).imp (p.toF base))

@[simp] lemma TExpr.eval_wk {M : Type} [PAModel M] {k : ℕ} (e : TExpr k) (v : Fin k → M) (a : M) :
    e.wk.eval (Fin.snoc v a) = e.eval v := by
  induction e with
  | var i => simp [TExpr.wk, TExpr.eval, Fin.snoc_castSucc]
  | nat _ => rfl
  | add _ _ i1 i2 => exact congrArg₂ (· + ·) i1 i2
  | mul _ _ i1 i2 => exact congrArg₂ (· * ·) i1 i2

@[simp] lemma TExpr.eval_map {M : Type} [PAModel M] {j k : ℕ} (f : Fin j → TExpr k)
    (e : TExpr j) (v : Fin k → M) : (e.map f).eval v = e.eval (fun i => (f i).eval v) := by
  induction e with
  | var _ | nat _ => rfl
  | add _ _ i1 i2 => exact congrArg₂ (· + ·) i1 i2
  | mul _ _ i1 i2 => exact congrArg₂ (· * ·) i1 i2

@[simp] lemma S1.eval_map {M : Type} [PAModel M] {j k : ℕ} (s : S1 j) :
    ∀ (f : Fin j → TExpr k) (v : Fin k → M),
      (s.map f).eval v ↔ s.eval (fun i => (f i).eval v) := by
  induction s generalizing k with
  | eq a b => intro f v; simp [S1.map, S1.eval]
  | and _ _ i1 i2 => intro f v; exact and_congr (i1 f v) (i2 f v)
  | or _ _ i1 i2 => intro f v; exact or_congr (i1 f v) (i2 f v)
  | @ex r p ih =>
    intro f v
    let g : Fin (r + 1) → TExpr (k + 1) := Fin.snoc (fun i => (f i).wk) (.var (Fin.last k))
    refine exists_congr fun a => (ih g (Fin.snoc v a)).trans ?_
    exact Iff.of_eq (congrArg p.eval (funext (Fin.lastCases (by simp [g, TExpr.eval])
      (fun i => by simp [g, Fin.snoc_castSucc]))))
  | @ball r t p ih =>
    intro f v; dsimp only [S1.map, S1.eval]; simp only [TExpr.eval_map]
    let g : Fin (r + 1) → TExpr (k + 1) := Fin.snoc (fun i => (f i).wk) (.var (Fin.last k))
    refine forall_congr' fun a => imp_congr_right fun _ => (ih g (Fin.snoc v a)).trans ?_
    exact Iff.of_eq (congrArg p.eval (funext (Fin.lastCases (by simp [g, TExpr.eval])
      (fun i => by simp [g, Fin.snoc_castSucc]))))

lemma TExpr.vars_toT (base : ℕ) {k : ℕ} (e : TExpr k) {z : ℕ} (hz : z ∈ (e.toT base).vars) :
    base ≤ z ∧ z < base + k := by
  induction e with
  | var i => simp [TExpr.toT, Term.vars] at hz; omega
  | nat n => dsimp only [TExpr.toT] at hz; rw [numeral_vars] at hz; exact nomatch hz
  | add _ _ i1 i2 => exact (Finset.mem_union.mp hz).elim i1 i2
  | mul _ _ i1 i2 => exact (Finset.mem_union.mp hz).elim i1 i2

lemma S1.freeVars_toF (base : ℕ) {k : ℕ} (s : S1 k) :
    ∀ {z : ℕ}, z ∈ (s.toF base).freeVars → base ≤ z ∧ z < base + k := by
  induction s with
  | eq a b =>
    intro z hz; exact (Finset.mem_union.mp hz).elim (a.vars_toT base) (b.vars_toT base)
  | and _ _ i1 i2 =>
    intro z hz
    simp only [S1.toF, Formula.and, Formula.neg, Formula.freeVars, Finset.union_empty] at hz
    exact (Finset.mem_union.mp hz).elim i1 i2
  | or _ _ i1 i2 =>
    intro z hz
    simp only [S1.toF, fOr, Formula.neg, Formula.freeVars, Finset.union_empty] at hz
    exact (Finset.mem_union.mp hz).elim i1 i2
  | ex p ih =>
    intro z hz
    simp only [S1.toF, fEx, Formula.neg, Formula.freeVars, Finset.union_empty,
      Finset.mem_erase] at hz
    have := ih hz.2; omega
  | ball t p ih =>
    intro z hz
    simp only [S1.toF, fEx, Formula.neg, Formula.freeVars, Term.vars, Finset.union_empty,
      Finset.mem_erase, Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with ⟨hz1, ⟨_, hzt | rfl | rfl⟩ | hzp⟩
    · exact t.vars_toT base hzt
    · exact (hz1 rfl).elim
    · contradiction
    · have := ih hzp; omega

@[simp] lemma TExpr.evalT_toT {M : Type} [PAModel M] (base : ℕ) {k : ℕ} (e : TExpr k)
    (env : ℕ → M) : evalT env (e.toT base) = e.eval (fun i => env (base + i.1)) := by
  induction e with
  | var _ => rfl
  | nat n => exact evalT_numeral env n
  | add _ _ i1 i2 => exact congrArg₂ (· + ·) i1 i2
  | mul _ _ i1 i2 => exact congrArg₂ (· * ·) i1 i2

lemma S1.holds_toF {M : Type} [PAModel M] (base : ℕ) {k : ℕ} (s : S1 k) :
    ∀ env : ℕ → M, Holds env (s.toF base) ↔ s.eval (fun i => env (base + i.1)) := by
  induction s with
  | eq a b => intro env; simp [S1.toF, S1.eval, Holds]
  | and p q i1 i2 => intro env; simp [S1.toF, S1.eval, Holds_and, i1 env, i2 env]
  | or p q i1 i2 => intro env; simp [S1.toF, S1.eval, Holds_or, i1 env, i2 env]
  | @ex k p ih =>
    intro env; simp only [S1.toF, S1.eval, Holds_ex]
    refine exists_congr fun a => (ih _).trans ?_
    exact Iff.of_eq (congrArg p.eval (funext (Fin.lastCases (by simp) (fun i => by
      have hne : base + i.1 ≠ base + k := by omega
      simp only [Fin.val_castSucc, Fin.snoc_castSucc, Function.update_of_ne hne]))))
  | @ball k t p ih =>
    intro env; simp only [S1.toF, S1.eval, Holds, Holds_ex, evalT]
    refine forall_congr' fun a => imp_congr ?_ ?_
    · refine exists_congr fun d => ?_
      have h1 : evalT (Function.update (Function.update env (base + k) a) (base + k + 1) d)
          (t.toT base) = t.eval (fun i => env (base + i.1)) := by
        rw [TExpr.evalT_toT]; congr 1; ext i
        have n1 : base + i.1 ≠ base + k + 1 := by omega
        have n2 : base + i.1 ≠ base + k := by omega
        rw [Function.update_of_ne n1, Function.update_of_ne n2]
      have n0 : base + k ≠ base + k + 1 := by omega
      rw [h1, Function.update_of_ne n0, Function.update_self, Function.update_self]
    · refine (ih _).trans ?_
      exact Iff.of_eq (congrArg p.eval (funext (Fin.lastCases (by simp) (fun i => by
        have hne : base + i.1 ≠ base + k := by omega
        simp only [Fin.val_castSucc, Fin.snoc_castSucc, Function.update_of_ne hne]))))

lemma S1.defN {M : Type} [PAModel M] {k : ℕ} (s : S1 k) : DefN (M := M) s.eval :=
  ⟨s.toF 0, fun _ => 0, fun v => ((s.holds_toF 0 _).trans (Iff.of_eq (congrArg s.eval
    (funext fun i => by simp [i.2])))).symm⟩

lemma S1.def1 {M : Type} [PAModel M] {k : ℕ} (s : S1 (k + 1)) (params : Fin k → M) :
    Def1 (fun a : M => s.eval (Fin.snoc params a)) := by
  refine ⟨k, s.toF 0, fun i => if h : i < k then params ⟨i, h⟩ else 0, fun a =>
    ((s.holds_toF 0 _).trans (Iff.of_eq (congrArg s.eval (funext (Fin.lastCases (by simp)
      fun j => by
        have hne : j.1 ≠ k := by omega
        simp [Fin.snoc_castSucc, Function.update_of_ne hne, j.2]))))).symm⟩

/-! ### Explicit `S1` arithmetization of `PA` syntax and `PAProves` -/

def S1.ex2 {k : ℕ} (p : S1 (k + 2)) : S1 k := .ex (.ex p)
def S1.ex3 {k : ℕ} (p : S1 (k + 3)) : S1 k := .ex (.ex (.ex p))
def S1.ex4 {k : ℕ} (p : S1 (k + 4)) : S1 k := .ex (.ex (.ex (.ex p)))

def sApp1 {k : ℕ} (s : S1 1) (a : TExpr k) : S1 k := s.map fun _ => a
def sApp2 {k : ℕ} (s : S1 2) (a b : TExpr k) : S1 k :=
  s.map fun i => if i.1 = 0 then a else b
def sApp3 {k : ℕ} (s : S1 3) (a b c : TExpr k) : S1 k :=
  s.map fun i => if i.1 = 0 then a else if i.1 = 1 then b else c
def sApp4 {k : ℕ} (s : S1 4) (a b c d : TExpr k) : S1 k :=
  s.map fun i => if i.1 = 0 then a else if i.1 = 1 then b else if i.1 = 2 then c else d

def tv {k : ℕ} (i : ℕ) (h : i < k := by omega) : TExpr k := .var ⟨i, h⟩

def sLt : S1 2 := .ex (.eq (tv 1) (.add (tv 0) (.add (tv 2) (.nat 1))))
def sLe : S1 2 := .ex (.eq (tv 1) (.add (tv 0) (tv 2)))
def sNe : S1 2 := .or (sApp2 sLt (tv 0) (tv 1)) (sApp2 sLt (tv 1) (tv 0))

def sPair : S1 3 :=
  .or (.and (sApp2 sLt (tv 0) (tv 1)) (.eq (tv 2) (.add (.mul (tv 1) (tv 1)) (tv 0))))
      (.and (sApp2 sLe (tv 1) (tv 0))
            (.eq (tv 2) (.add (.add (.mul (tv 0) (tv 0)) (tv 0)) (tv 1))))

/-- `letP a b body` binds `v_k = mPair a b` in `body : S1 (k + 1)`. -/
def letP {k : ℕ} (a b : TExpr k) (body : S1 (k + 1)) : S1 k :=
  .ex (.and (sApp3 sPair a.wk b.wk (.var (Fin.last k))) body)

/-- `eqP target a b` asserts `target = mPair a b`. -/
def eqP {k : ℕ} (target a b : TExpr k) : S1 k := sApp3 sPair a b target

/-- `eqP2 target tag a b` asserts `target = mPair tag (mPair a b)`. -/
def eqP2 {k : ℕ} (target : TExpr k) (tag : ℕ) (a b : TExpr k) : S1 k :=
  letP a b (eqP target.wk (.nat tag) (.var (Fin.last k)))

/-- `sBeta(c, d, i, v)` expresses `mBetaRel c d i v`. -/
def sBeta : S1 4 :=
  let m : TExpr 5 := .add (.mul (.add (tv 2) (.nat 1)) (tv 1)) (.nat 1)
  .ex (.and (.eq (tv 0) (.add (.mul m (tv 4)) (tv 3))) (sApp2 sLt (tv 3) m))

section S1BasicEval

variable {M : Type} [PAModel M]

@[simp] lemma eval_sApp1 {k : ℕ} (s : S1 1) (a : TExpr k) (v : Fin k → M) :
    (sApp1 s a).eval v ↔ s.eval (fun _ => a.eval v) := S1.eval_map s _ v

lemma eval_sLt (a b : M) : sLt.eval (fun i => if i.1 = 0 then a else b) ↔ mLt a b := by
  simp [sLt, S1.eval, TExpr.eval, tv, Fin.snoc, mLt, mOfNat_one]

lemma eval_sLe (a b : M) : sLe.eval (fun i => if i.1 = 0 then a else b) ↔ mLe a b := by
  simp [sLe, S1.eval, TExpr.eval, tv, Fin.snoc, mLe]

@[simp] lemma eval_sApp2_sLt {k : ℕ} (a b : TExpr k) (v : Fin k → M) :
    (sApp2 sLt a b).eval v ↔ mLt (a.eval v) (b.eval v) := by
  exact (S1.eval_map sLt _ v).trans (eval_sLt (a.eval v) (b.eval v))

@[simp] lemma eval_sApp2_sLe {k : ℕ} (a b : TExpr k) (v : Fin k → M) :
    (sApp2 sLe a b).eval v ↔ mLe (a.eval v) (b.eval v) := by
  exact (S1.eval_map sLe _ v).trans (eval_sLe (a.eval v) (b.eval v))

@[simp] lemma eval_sApp2_sNe {k : ℕ} (a b : TExpr k) (v : Fin k → M) :
    (sApp2 sNe a b).eval v ↔ a.eval v ≠ b.eval v := by
  rw [sApp2, S1.eval_map]
  simp only [sNe, S1.eval, eval_sApp2_sLt, TExpr.eval, tv, ↓reduceIte, one_ne_zero]
  rcases m_trichotomy (a.eval v) (b.eval v) with h | he | h
  · exact ⟨fun _ e => mLt_irrefl _ (e ▸ h), fun _ => Or.inl h⟩
  · simp [he, mLt_irrefl]
  · exact ⟨fun _ e => mLt_irrefl _ (e ▸ h), fun _ => Or.inr h⟩

@[simp] lemma eval_sApp3_sPair {k : ℕ} (a b c : TExpr k) (v : Fin k → M) :
    (sApp3 sPair a b c).eval v ↔ c.eval v = mPair (a.eval v) (b.eval v) := by
  simp only [sApp3, S1.eval_map, sPair, S1.eval, eval_sApp2_sLt, eval_sApp2_sLe, TExpr.eval, tv]
  simpa using (mPair_spec (a.eval v) (b.eval v) (c.eval v)).symm

@[simp] lemma eval_letP {k : ℕ} (a b : TExpr k) (body : S1 (k + 1)) (v : Fin k → M) :
    (letP a b body).eval v ↔ body.eval (Fin.snoc v (mPair (a.eval v) (b.eval v))) := by
  simp [letP, S1.eval, TExpr.eval]

@[simp] lemma eval_eqP {k : ℕ} (t a b : TExpr k) (v : Fin k → M) :
    (eqP t a b).eval v ↔ t.eval v = mPair (a.eval v) (b.eval v) := eval_sApp3_sPair a b t v

@[simp] lemma eval_eqP2 {k : ℕ} (t : TExpr k) (tag : ℕ) (a b : TExpr k) (v : Fin k → M) :
    (eqP2 t tag a b).eval v ↔
      t.eval v = mPair (mOfNat tag) (mPair (a.eval v) (b.eval v)) := by
  simp [eqP2, TExpr.eval]

@[simp] lemma eval_sApp4_sBeta {k : ℕ} (c d i w : TExpr k) (v : Fin k → M) :
    (sApp4 sBeta c d i w).eval v ↔ mBetaRel (c.eval v) (d.eval v) (i.eval v) (w.eval v) := by
  simp [sApp4, sBeta, S1.eval, TExpr.eval, tv, Fin.snoc, mBetaRel, mModRel, mOfNat_one]

/-- Generic `β`-coded trace schema in `S1`: given a step predicate
`step : (c d idx cur : TExpr _) → S1 _`, builds `∃ c d n, β(c,d,n,target) ∧ ∀ k < n+1, ∃ cur,
β(c,d,k,cur) ∧ step c d k cur`. -/
def mkTrace {k : ℕ} (target : TExpr k)
    (step : {m : ℕ} → k + 5 ≤ m → (prev : {r : ℕ} → m ≤ r → TExpr r → S1 r) → TExpr m → S1 m) : S1 k :=
  -- `k`:c, `k+1`:d, `k+2`:n, `k+3`:idx, `k+4`:cur
  .ex (.ex (.ex (.and
    (sApp4 sBeta (.var ⟨k, by omega⟩) (.var ⟨k + 1, by omega⟩) (.var ⟨k + 2, by omega⟩)
      target.wk.wk.wk)
    (.ball (.add (.var ⟨k + 2, by omega⟩) (.nat 1))
      (.ex (.and
        (sApp4 sBeta (.var ⟨k, by omega⟩) (.var ⟨k + 1, by omega⟩)
          (.var ⟨k + 3, by omega⟩) (.var ⟨k + 4, by omega⟩))
        (step (m := k + 5) (le_refl _)
          (fun {r} (hr : k + 5 ≤ r) e => .ex (.and
            (sApp2 sLt (.var (Fin.last r)) (.var ⟨k + 3, by omega⟩))
            (sApp4 sBeta (.var ⟨k, by omega⟩) (.var ⟨k + 1, by omega⟩)
              (.var (Fin.last r)) e.wk)))
          (.var ⟨k + 4, by omega⟩))))))))

def mTrace (Step : M → (M → Prop) → Prop) (x : M) : Prop :=
  ∃ c d n : M, mBetaRel c d n x ∧
    ∀ idx : M, mLt idx (n + 1) → ∃ cur : M, mBetaRel c d idx cur ∧
      Step cur (fun y => ∃ j : M, mLt j idx ∧ mBetaRel c d j y)

lemma mTrace_base {Step : M → (M → Prop) → Prop} {x : M}
    (hmono : ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → Step z P → Step z Q)
    (h0 : Step x (fun _ => False)) : mTrace Step x := by
  refine ⟨x, x + 1, 0, m_beta_single x, fun idx hi => ?_⟩
  rcases (mLt_succ_iff idx 0).mp hi with h | rfl
  · exact (mNot_lt_zero idx h).elim
  · exact ⟨x, m_beta_single x, hmono x _ _ (fun _ => False.elim) h0⟩

lemma mTrace_step1 {Step : M → (M → Prop) → Prop} {a x : M}
    (hmono : ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → Step z P → Step z Q)
    (ha : mTrace Step a) (hx : ∀ P : M → Prop, P a → Step x P) : mTrace Step x := by
  obtain ⟨c, d, n, hna, hstep⟩ := ha
  obtain ⟨c', d', hprev, hnx⟩ := m_beta_snoc (n + 1) c d x
  refine ⟨c', d', n + 1, hnx, fun idx hi => ?_⟩
  rcases (mLt_succ_iff idx (n + 1)).mp hi with hlt | rfl
  · obtain ⟨cur, hcur, hs⟩ := hstep idx hlt
    exact ⟨cur, hprev idx hlt cur hcur,
      hmono cur _ _ (fun y ⟨j, hj, hbj⟩ => ⟨j, hj, hprev j (mLt_trans hj hlt) y hbj⟩) hs⟩
  · exact ⟨x, hnx, hx _ ⟨n, ⟨0, by ring⟩, hprev n ⟨0, by ring⟩ a hna⟩⟩

lemma mTrace_step2 {Step : M → (M → Prop) → Prop} {a b x : M}
    (hmono : ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → Step z P → Step z Q)
    (ha : mTrace Step a) (hb : mTrace Step b)
    (hx : ∀ P : M → Prop, P a → P b → Step x P) : mTrace Step x := by
  obtain ⟨c₁, d₁, n₁, hna, hs₁⟩ := ha
  obtain ⟨c₂, d₂, n₂, hnb, hs₂⟩ := hb
  obtain ⟨cm, dm, hp₁, hp₂⟩ := m_beta_append (n₁ + 1) c₁ d₁ (n₂ + 1) c₂ d₂
  let N := (n₁ + 1) + (n₂ + 1)
  obtain ⟨c', d', hprev, hNx⟩ := m_beta_snoc N cm dm x
  have h1 : ∀ i, mLt i (n₁ + 1) → ∀ v, mBetaRel c₁ d₁ i v → mBetaRel c' d' i v :=
    fun i hi v hv => hprev i (let ⟨t, et⟩ := hi; ⟨t + (n₂ + 1), by dsimp [N]; rw [et]; ring⟩)
      v (hp₁ i hi v hv)
  have h2 : ∀ j, mLt j (n₂ + 1) → ∀ v, mBetaRel c₂ d₂ j v → mBetaRel c' d' (n₁ + 1 + j) v :=
    fun j hj v hv => hprev _ (let ⟨t, et⟩ := hj; ⟨t, by dsimp [N]; rw [et]; ring⟩)
      v (hp₂ j hj v hv)
  refine ⟨c', d', N, hNx, fun idx hi => ?_⟩
  rcases (mLt_succ_iff idx N).mp hi with hlt | rfl
  · rcases m_trichotomy idx (n₁ + 1) with hlo | heq | ⟨j, rfl⟩
    · obtain ⟨cur, hcur, hs⟩ := hs₁ idx hlo
      exact ⟨cur, h1 idx hlo cur hcur,
        hmono cur _ _ (fun y ⟨r, hr, hbr⟩ => ⟨r, hr, h1 r (mLt_trans hr hlo) y hbr⟩) hs⟩
    · subst heq
      have h0 : mLt (0 : M) (n₂ + 1) := ⟨n₂, by ring⟩
      obtain ⟨cur, hcur, hs⟩ := hs₂ 0 h0
      exact ⟨cur, by simpa using h2 0 h0 cur hcur,
        hmono cur _ _ (fun _ ⟨r, hr, _⟩ => (mNot_lt_zero r hr).elim) hs⟩
    · have hj : mLt (j + 1) (n₂ + 1) := by
        rcases hlt with ⟨t, ht⟩
        exact ⟨t, m_add_left_cancel (a := n₁ + 1) (by convert ht using 1; ring)⟩
      obtain ⟨cur, hcur, hs⟩ := hs₂ (j + 1) hj
      refine ⟨cur, h2 (j + 1) hj cur hcur, hmono cur _ _ (fun y ⟨r, hr, hbr⟩ => ?_) hs⟩
      exact ⟨n₁ + 1 + r, let ⟨t, et⟩ := hr; ⟨t, by rw [et]; ring⟩,
        h2 r (mLt_trans hr hj) y hbr⟩
  · refine ⟨x, hNx, hx _ ⟨n₁, ⟨n₂ + 1, by dsimp [N]; ring⟩, h1 n₁ ⟨0, by ring⟩ a hna⟩
      ⟨n₁ + 1 + n₂, ⟨0, by dsimp [N]; ring⟩, h2 n₂ ⟨0, by ring⟩ b hnb⟩⟩

lemma mTrace_nat_elim {Step : ℕ → (ℕ → Prop) → Prop} {Q : ℕ → Prop}
    (hstep : ∀ z (P : ℕ → Prop), (∀ y, P y → Q y) → Step z P → Q z)
    {x : ℕ} (ht : mTrace (M := ℕ) Step x) : Q x := by
  obtain ⟨c, d, n, hnx, hall⟩ := ht
  have hk : ∀ k : ℕ, mLt (M := ℕ) k (n + 1) → ∀ cur, mBetaRel (M := ℕ) c d k cur → Q cur := by
    intro k; refine Nat.strongRecOn k fun k ih hk cur hcur => ?_
    obtain ⟨cur', hcur', hs⟩ := hall k hk
    rw [m_beta_unique hcur hcur']
    refine hstep cur' _ (fun y ⟨j, hj, hbj⟩ => ?_) hs
    have hjk : j < k := by rcases hj with ⟨t, ht⟩; omega
    exact ih j hjk (mLt_trans hj hk) y hbj
  exact hk n ⟨0, by ring⟩ x hnx

end S1BasicEval

/-! #### The 8 arithmetized predicates: `sIsNum, sIsTerm, sNotInT, sIsForm, sNotFree, sSubstT,
sSubstF, sProv` -/

def sIsNum : S1 2 :=
  -- 0:a, 1:u, 2:c, 3:d, 4:i, 5:vi, 6:svi
  .ex (.ex (.and (sApp4 sBeta (tv 2) (tv 3) (.nat 0) (.nat Term.zero.code))
    (.and (sApp4 sBeta (tv 2) (tv 3) (tv 0) (tv 1))
      (.ball (tv 0) (.ex (.and (sApp4 sBeta (tv 2) (tv 3) (tv 4) (tv 5))
        (letP (.nat 2) (tv 5)
          (sApp4 sBeta (tv 2) (tv 3) (.add (tv 4) (.nat 1)) (tv 6)))))))))

def sIsTerm : S1 1 :=
  mkTrace (tv 0) fun {m} hm prev cur =>
    .or (.ex (eqP cur.wk (.nat 0) (.var (Fin.last m))))
    (.or (.eq cur (.nat Term.zero.code))
    (.or (.ex (.and (prev (by omega) (.var (Fin.last m))) (eqP cur.wk (.nat 2) (.var (Fin.last m)))))
      (.ex (.ex (.and (prev (by omega) (.var ⟨m, by omega⟩)) (.and (prev (by omega) (.var ⟨m + 1, by omega⟩))
        (.or (eqP2 cur.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))
             (eqP2 cur.wk.wk 4 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)))))))))

def sNotInT : S1 2 :=
  mkTrace (tv 0) fun {m} hm prev cur =>
    let x : TExpr m := .var ⟨1, by omega⟩
    .or (.ex (.and (sApp2 sNe (.var (Fin.last m)) x.wk)
                   (eqP cur.wk (.nat 0) (.var (Fin.last m)))))
    (.or (.eq cur (.nat Term.zero.code))
    (.or (.ex (.and (prev (by omega) (.var (Fin.last m))) (eqP cur.wk (.nat 2) (.var (Fin.last m)))))
      (.ex (.ex (.and (prev (by omega) (.var ⟨m, by omega⟩)) (.and (prev (by omega) (.var ⟨m + 1, by omega⟩))
        (.or (eqP2 cur.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))
             (eqP2 cur.wk.wk 4 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)))))))))

def sIsForm : S1 1 :=
  mkTrace (tv 0) fun {m} hm prev cur =>
    .or (.eq cur (.nat Formula.bot.code))
    (.or (.ex (.ex (.and (sApp1 sIsTerm (.var ⟨m, by omega⟩))
           (.and (sApp1 sIsTerm (.var ⟨m + 1, by omega⟩))
             (eqP2 cur.wk.wk 1 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))))))
    (.or (.ex (.ex (.and (prev (by omega) (.var ⟨m, by omega⟩)) (.and (prev (by omega) (.var ⟨m + 1, by omega⟩))
             (eqP2 cur.wk.wk 2 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))))))
         (.ex (.ex (.and (prev (by omega) (.var ⟨m + 1, by omega⟩))
             (eqP2 cur.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)))))))

def sNotFree : S1 2 :=
  mkTrace (tv 0) fun {m} hm prev cur =>
    let x : TExpr m := .var ⟨1, by omega⟩
    .or (.eq cur (.nat Formula.bot.code))
    (.or (.ex (.ex (.and (sApp2 sNotInT (.var ⟨m, by omega⟩) x.wk.wk)
           (.and (sApp2 sNotInT (.var ⟨m + 1, by omega⟩) x.wk.wk)
             (eqP2 cur.wk.wk 1 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))))))
    (.or (.ex (.ex (.and (prev (by omega) (.var ⟨m, by omega⟩)) (.and (prev (by omega) (.var ⟨m + 1, by omega⟩))
             (eqP2 cur.wk.wk 2 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))))))
    (.or (.ex (.and (sApp1 sIsForm (.var (Fin.last m)))
             (eqP2 cur.wk 3 x.wk (.var (Fin.last m)))))
         (.ex (.ex (.and (sApp2 sNe (.var ⟨m, by omega⟩) x.wk.wk)
           (.and (prev (by omega) (.var ⟨m + 1, by omega⟩))
             (eqP2 cur.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)))))))))

/-- Helper: `eqPP cur a b` binds `pa = a, pb = b` and asserts `cur = mPair pa pb`. -/
def eqPairOf2 {m : ℕ} (cur : TExpr m) (tag : ℕ) (a1 a2 r1 r2 : TExpr m) : S1 m :=
  letP a1 a2 (letP (.nat tag) (.var ⟨m, by omega⟩)
    (letP r1.wk.wk r2.wk.wk (letP (.nat tag) (.var ⟨m + 2, by omega⟩)
      (eqP cur.wk.wk.wk.wk (.var ⟨m + 1, by omega⟩) (.var ⟨m + 3, by omega⟩)))))

def sSubstT : S1 4 :=
  -- 0:t, 1:x, 2:u, 3:r
  .and (sApp1 sIsTerm (tv 2))
    (letP (tv 0) (tv 3)
      (mkTrace (tv 4) fun {m} hm prev cur =>
        let x : TExpr m := .var ⟨1, by omega⟩
        let u : TExpr m := .var ⟨2, by omega⟩
        .or (letP (.nat 0) x (eqP cur.wk (.var (Fin.last m)) u.wk))
        (.or (.ex (.and (sApp2 sNe (.var ⟨m, by omega⟩) x.wk)
               (letP (.nat 0) (.var ⟨m, by omega⟩)
                 (eqP cur.wk.wk (.var ⟨m + 1, by omega⟩) (.var ⟨m + 1, by omega⟩)))))
        (.or (.eq cur (.nat (Nat.pair Term.zero.code Term.zero.code)))
        (.or (.ex (.ex (.and (letP (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)
                               (prev (by omega) (.var ⟨m + 2, by omega⟩)))
               (letP (.nat 2) (.var ⟨m, by omega⟩)
                 (letP (.nat 2) (.var ⟨m + 1, by omega⟩)
                   (eqP cur.wk.wk.wk.wk (.var ⟨m + 2, by omega⟩) (.var ⟨m + 3, by omega⟩)))))))
             (.ex (.ex (.ex (.ex
               (.and (letP (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)
                       (prev (by omega) (.var ⟨m + 4, by omega⟩)))
               (.and (letP (.var ⟨m + 2, by omega⟩) (.var ⟨m + 3, by omega⟩)
                       (prev (by omega) (.var ⟨m + 4, by omega⟩)))
                 (.or (eqPairOf2 cur.wk.wk.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 2, by omega⟩)
                        (.var ⟨m + 1, by omega⟩) (.var ⟨m + 3, by omega⟩))
                      (eqPairOf2 cur.wk.wk.wk.wk 4 (.var ⟨m, by omega⟩) (.var ⟨m + 2, by omega⟩)
                        (.var ⟨m + 1, by omega⟩) (.var ⟨m + 3, by omega⟩))))))))))))))

def sSubstF : S1 4 :=
  -- 0:f, 1:x, 2:u, 3:r
  .and (sApp1 sIsTerm (tv 2))
    (letP (tv 0) (tv 3)
      (mkTrace (tv 4) fun {m} hm prev cur =>
        let x : TExpr m := .var ⟨1, by omega⟩
        let u : TExpr m := .var ⟨2, by omega⟩
        .or (.eq cur (.nat (Nat.pair Formula.bot.code Formula.bot.code)))
        (.or (.ex (.ex (.ex (.ex
               (.and (sApp4 sSubstT (.var ⟨m, by omega⟩) x.wk.wk.wk.wk u.wk.wk.wk.wk
                       (.var ⟨m + 1, by omega⟩))
               (.and (sApp4 sSubstT (.var ⟨m + 2, by omega⟩) x.wk.wk.wk.wk u.wk.wk.wk.wk
                       (.var ⟨m + 3, by omega⟩))
                 (eqPairOf2 cur.wk.wk.wk.wk 1 (.var ⟨m, by omega⟩) (.var ⟨m + 2, by omega⟩)
                   (.var ⟨m + 1, by omega⟩) (.var ⟨m + 3, by omega⟩))))))))
        (.or (.ex (.ex (.ex (.ex
               (.and (letP (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)
                       (prev (by omega) (.var ⟨m + 4, by omega⟩)))
               (.and (letP (.var ⟨m + 2, by omega⟩) (.var ⟨m + 3, by omega⟩)
                       (prev (by omega) (.var ⟨m + 4, by omega⟩)))
                 (eqPairOf2 cur.wk.wk.wk.wk 2 (.var ⟨m, by omega⟩) (.var ⟨m + 2, by omega⟩)
                   (.var ⟨m + 1, by omega⟩) (.var ⟨m + 3, by omega⟩))))))))
        (.or (.ex (.and (sApp1 sIsForm (.var ⟨m, by omega⟩))
               (eqPairOf2 cur.wk 3 x.wk (.var ⟨m, by omega⟩) x.wk (.var ⟨m, by omega⟩))))
        (.or (.ex (.ex (.and (sApp2 sNe (.var ⟨m, by omega⟩) x.wk.wk)
               (.and (sApp2 sNotFree (.var ⟨m + 1, by omega⟩) x.wk.wk)
                 (eqPairOf2 cur.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)
                   (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))))))
             (.ex (.ex (.ex (.and (sApp2 sNe (.var ⟨m, by omega⟩) x.wk.wk.wk)
               (.and (sApp2 sNotInT u.wk.wk.wk (.var ⟨m, by omega⟩))
               (.and (letP (.var ⟨m + 1, by omega⟩) (.var ⟨m + 2, by omega⟩)
                       (prev (by omega) (.var ⟨m + 3, by omega⟩)))
                 (eqPairOf2 cur.wk.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩)
                   (.var ⟨m, by omega⟩) (.var ⟨m + 2, by omega⟩))))))))))))))

/-- Helper: `letImp a b body` binds `v_k = mImpC a b`, `letAll x a body` binds `v_k = mAllC x a`,
`letEq a b body` binds `v_k = mEqC a b`. -/
def letTag2 {k : ℕ} (tag : ℕ) (a b : TExpr k) (body : S1 (k + 1)) : S1 k :=
  letP a b (letP (.nat tag) (.var ⟨k, by omega⟩)
    (body.map (Fin.snoc (fun i : Fin k => .var ⟨i.1, by omega⟩) (.var ⟨k + 1, by omega⟩))))

def letEqC {k : ℕ} := @letTag2 k 1
def letImpC {k : ℕ} := @letTag2 k 2
def letAllC {k : ℕ} := @letTag2 k 3
def letNegC {k : ℕ} (a : TExpr k) (body : S1 (k + 1)) : S1 k :=
  letImpC a (.nat Formula.bot.code) body

def axSuccNeZero : Formula := .all 0 ((Formula.eq (.succ (.var 0)) .zero).neg)
def axSuccInj : Formula :=
  .all 0 (.all 1 ((Formula.eq (.succ (.var 0)) (.succ (.var 1))).imp (.eq (.var 0) (.var 1))))
def axAddZero : Formula := .all 0 (.eq (.add (.var 0) .zero) (.var 0))
def axAddSucc : Formula :=
  .all 0 (.all 1 (.eq (.add (.var 0) (.succ (.var 1))) (.succ (.add (.var 0) (.var 1)))))
def axMulZero : Formula := .all 0 (.eq (.mul (.var 0) .zero) .zero)
def axMulSucc : Formula :=
  .all 0 (.all 1 (.eq (.mul (.var 0) (.succ (.var 1))) (.add (.mul (.var 0) (.var 1)) (.var 0))))

def sAxiom : S1 1 :=
  -- 1. propK: a -> (b -> a)
  .or (.ex (.ex (.and (sApp1 sIsForm (tv 1)) (.and (sApp1 sIsForm (tv 2))
        (letImpC (tv 2) (tv 1) (eqP2 (tv 0) 2 (tv 1) (tv 3)))))))
  -- 2. propS: (a -> (b -> c)) -> ((a -> b) -> (a -> c))
  (.or (.ex (.ex (.ex (.and (sApp1 sIsForm (tv 1)) (.and (sApp1 sIsForm (tv 2))
        (.and (sApp1 sIsForm (tv 3))
          (letImpC (tv 2) (tv 3) (letImpC (tv 1) (tv 4)
            (letImpC (tv 1) (tv 2) (letImpC (tv 1) (tv 3)
              (letImpC (tv 6) (tv 7) (eqP2 (tv 0) 2 (tv 5) (tv 8)))))))))))))
  -- 3. dne: ¬¬a -> a
  (.or (.ex (.and (sApp1 sIsForm (tv 1))
        (letNegC (tv 1) (letNegC (tv 2) (eqP2 (tv 0) 2 (tv 3) (tv 1))))))
  -- 4. allElim: (∀ x, a) -> r  with sSubstF(a, x, t, r)
  (.or (.ex (.ex (.ex (.ex (.and (sApp4 sSubstF (tv 2) (tv 1) (tv 3) (tv 4))
        (letAllC (tv 1) (tv 2) (eqP2 (tv 0) 2 (tv 5) (tv 4))))))))
  -- 5. allImp: (∀ x, a -> b) -> ((∀ x, a) -> (∀ x, b))
  (.or (.ex (.ex (.ex (.and (sApp1 sIsForm (tv 2)) (.and (sApp1 sIsForm (tv 3))
        (letImpC (tv 2) (tv 3) (letAllC (tv 1) (tv 4) (letAllC (tv 1) (tv 2)
          (letAllC (tv 1) (tv 3) (letImpC (tv 6) (tv 7) (eqP2 (tv 0) 2 (tv 5) (tv 8))))))))))))
  -- 6. allIntro: a -> ∀ x, a  with sNotFree(a, x)
  (.or (.ex (.ex (.and (sApp2 sNotFree (tv 2) (tv 1))
        (letAllC (tv 1) (tv 2) (eqP2 (tv 0) 2 (tv 2) (tv 3))))))
  -- 7. eqRefl: t = t  with sIsTerm(t)
  (.or (.ex (.and (sApp1 sIsTerm (tv 1)) (eqP2 (tv 0) 1 (tv 1) (tv 1))))
  -- 8. eqSubst: (t1 = t2) -> (r1 -> r2)  with sSubstF(a, x, t1, r1) ∧ sSubstF(a, x, t2, r2)
  (.or (.ex (.ex (.ex (.ex (.ex (.ex
        (.and (sApp4 sSubstF (tv 2) (tv 1) (tv 3) (tv 5))
        (.and (sApp4 sSubstF (tv 2) (tv 1) (tv 4) (tv 6))
          (letEqC (tv 3) (tv 4) (letImpC (tv 5) (tv 6) (eqP2 (tv 0) 2 (tv 7) (tv 8))))))))))))
  -- 9-14. Six closed arithmetic axioms
  (.or (.eq (tv 0) (.nat axSuccNeZero.code))
  (.or (.eq (tv 0) (.nat axSuccInj.code))
  (.or (.eq (tv 0) (.nat axAddZero.code))
  (.or (.eq (tv 0) (.nat axAddSucc.code))
  (.or (.eq (tv 0) (.nat axMulZero.code))
  (.or (.eq (tv 0) (.nat axMulSucc.code))
  -- 15. induction: a0 -> ((∀ x, a -> as) -> ∀ x, a)
       (.ex (.ex (.ex (.ex
         (.and (sApp4 sSubstF (tv 2) (tv 1) (.nat Term.zero.code) (tv 3))
         (.and (letP (.nat 0) (tv 1) (letP (.nat 2) (tv 5)
                 (sApp4 sSubstF (tv 2) (tv 1) (tv 6) (tv 4))))
           (letImpC (tv 2) (tv 4) (letAllC (tv 1) (tv 5) (letAllC (tv 1) (tv 2)
             (letImpC (tv 6) (tv 7) (eqP2 (tv 0) 2 (tv 3) (tv 8))))))))))))))))))))))))
)
def sProv : S1 1 :=
  mkTrace (tv 0) fun {m} hm prev cur =>
    .or (sApp1 sAxiom cur)
    (.or (.ex (.and (prev (by omega) (.var ⟨m, by omega⟩))
           (letImpC (.var ⟨m, by omega⟩) cur.wk (prev (by omega) (.var ⟨m + 1, by omega⟩)))))
         (.ex (.ex (.and (prev (by omega) (.var ⟨m + 1, by omega⟩))
           (eqP2 cur.wk.wk 3 (.var ⟨m, by omega⟩) (.var ⟨m + 1, by omega⟩))))))

def sSubst0Num : S1 2 :=
  -- 0:a, 1:r, 2:u
  .ex (.and (sApp2 sIsNum (tv 0) (tv 2)) (sApp4 sSubstF (tv 0) (.nat 0) (tv 2) (tv 1)))

def sIffProv (aCode : ℕ) : S1 1 :=
  -- 0:b; build p = mIffC (mOfNat aCode) b and check sProv(p)
  letImpC (.nat aCode) (tv 0)        -- 1: a -> b
    (letImpC (tv 0) (.nat aCode)     -- 2: b -> a
      (letNegC (tv 2)                -- 3: ¬(b -> a)
        (letImpC (tv 1) (tv 3)       -- 4: (a -> b) -> ¬(b -> a)
          (letNegC (tv 4)            -- 5: (a <-> b)
            (sApp1 sProv (tv 5))))))

/-! ### Semantic properties of the arithmetized predicates in any `PAModel M` -/

section MetaInModel

variable {M : Type} [PAModel M]

lemma snoc_lt {α : Type} {n : ℕ} (u : Fin n → α) (x : α) (i : ℕ) (h : i < n + 1)
    (hlt : i < n) : Fin.snoc (α := fun _ => α) u x ⟨i, h⟩ = u ⟨i, hlt⟩ := by simp [Fin.snoc, hlt]

@[simp] lemma snoc_eq_last {α : Type} {n : ℕ} (u : Fin n → α) (x : α) (h : n < n + 1) :
    Fin.snoc (α := fun _ => α) u x ⟨n, h⟩ = x := by simp [Fin.snoc]

def mIsNum (a u : M) : Prop := sIsNum.eval fun i => if i.1 = 0 then a else u
def mIsTerm (t : M) : Prop := sIsTerm.eval fun _ => t
def mNotInT (t x : M) : Prop := sNotInT.eval fun i => if i.1 = 0 then t else x
def mIsForm (f : M) : Prop := sIsForm.eval fun _ => f
def mNotFree (f x : M) : Prop := sNotFree.eval fun i => if i.1 = 0 then f else x
def mSubstT (t x u r : M) : Prop :=
  sSubstT.eval fun i => if i.1 = 0 then t else if i.1 = 1 then x else if i.1 = 2 then u else r
def mSubstF (f x u r : M) : Prop :=
  sSubstF.eval fun i => if i.1 = 0 then f else if i.1 = 1 then x else if i.1 = 2 then u else r
def mAxiom (g : M) : Prop := sAxiom.eval fun _ => g
def mProv (f : M) : Prop := sProv.eval fun _ => f

@[simp] lemma eval_letTag2 {k : ℕ} (tag : ℕ) (a b : TExpr k) (body : S1 (k + 1)) (v : Fin k → M) :
    (letTag2 tag a b body).eval v ↔
      body.eval (Fin.snoc v (mPair (mOfNat tag) (mPair (a.eval v) (b.eval v)))) := by
  simp only [letTag2, eval_letP, S1.eval_map, TExpr.eval]
  refine Iff.of_eq (congrArg body.eval (funext (Fin.lastCases (by simp [TExpr.eval]) fun i => ?_)))
  have h1 : i.1 < k + 1 := by omega
  have h2 : i.1 < k := i.2
  simp [Fin.snoc, h1, h2, TExpr.eval]

@[simp] lemma eval_eqPairOf2 {m : ℕ} (cur : TExpr m) (tag : ℕ) (a1 a2 r1 r2 : TExpr m)
    (v : Fin m → M) :
    (eqPairOf2 cur tag a1 a2 r1 r2).eval v ↔
      cur.eval v = mPair (mPair (mOfNat tag) (mPair (a1.eval v) (a2.eval v)))
                         (mPair (mOfNat tag) (mPair (r1.eval v) (r2.eval v))) := by
  simp +arith only [cast_eq, eqPairOf2, eval_letP, eval_eqP, TExpr.eval, TExpr.eval_wk,
    Fin.snoc, Fin.castLT_mk, ↓reduceDIte]

lemma mIsNum_iff (a u : M) : mIsNum a u ↔
    ∃ c d : M, mBetaRel c d 0 mZeroC ∧ mBetaRel c d a u ∧
      ∀ i : M, mLt i a → ∃ vi : M, mBetaRel c d i vi ∧ mBetaRel c d (i + 1) (mSuccC vi) := by
  simp [mIsNum, sIsNum, S1.eval, TExpr.eval, tv, Fin.snoc, mZeroC, mSuccC, mOfNat_one,
    mOfNat_one, mOfNat_zero]

lemma mIsNum_zero : mIsNum (0 : M) mZeroC :=
  (mIsNum_iff _ _).mpr ⟨mZeroC, mZeroC + 1, m_beta_single _, m_beta_single _,
    fun i hi => (mNot_lt_zero i hi).elim⟩

lemma mIsNum_succ {a u : M} (h : mIsNum a u) : mIsNum (a + 1) (mSuccC u) := by
  obtain ⟨c, d, h0, ha, hstep⟩ := (mIsNum_iff a u).mp h
  obtain ⟨c', d', hprev, hnew⟩ := m_beta_snoc (a + 1) c d (mSuccC u)
  refine (mIsNum_iff _ _).mpr ⟨c', d', hprev 0 ⟨a, by ring⟩ _ h0, hnew, fun i hi => ?_⟩
  rcases (mLt_succ_iff i a).mp hi with hlt | rfl
  · obtain ⟨vi, h1, h2⟩ := hstep i hlt
    exact ⟨vi, hprev i (mLt_trans hlt ⟨0, by ring⟩) _ h1,
      hprev (i + 1) (let ⟨t, et⟩ := hlt; ⟨t, by rw [et]; ring⟩) _ h2⟩
  · exact ⟨u, hprev _ ⟨0, by ring⟩ _ ha, hnew⟩

lemma mIsNum_total (a : M) : ∃ u : M, mIsNum a u := by
  have hd : Def1 (fun x : M => (S1.ex sIsNum).eval (Fin.snoc Fin.elim0 x)) :=
    (S1.ex sIsNum).def1 Fin.elim0
  have heq : ∀ x : M, (S1.ex sIsNum).eval (Fin.snoc Fin.elim0 x) ↔ ∃ u : M, mIsNum x u :=
    fun x => exists_congr fun u => Iff.of_eq (congrArg sIsNum.eval (funext fun i => by
      have hi := i.2
      by_cases h : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h]; simp [Fin.snoc]
      · have h1 : i.1 = 1 := by omega
        rw [show i = ⟨1, by omega⟩ from Fin.ext h1]; simp [Fin.snoc]))
  exact (heq a).mp (hd.ind ((heq 0).mpr ⟨mZeroC, mIsNum_zero⟩)
    (fun b ih => let ⟨u, hu⟩ := (heq b).mp ih; (heq (b + 1)).mpr ⟨mSuccC u, mIsNum_succ hu⟩) a)

lemma mIsNum_unique {a u₁ u₂ : M} (h₁ : mIsNum a u₁) (h₂ : mIsNum a u₂) : u₁ = u₂ := by
  obtain ⟨c₁, d₁, h0₁, ha₁, hs₁⟩ := (mIsNum_iff a u₁).mp h₁
  obtain ⟨c₂, d₂, h0₂, ha₂, hs₂⟩ := (mIsNum_iff a u₂).mp h₂
  have hdef : Def1 (fun i : M => mLe i a →
      ∀ v₁ v₂, mBetaRel c₁ d₁ i v₁ → mBetaRel c₂ d₂ i v₂ → v₁ = v₂) := by
    have h := defN_all (defN_all (defN_imp
      (defN_betaRel (k := 3) (.const c₁) (.const d₁) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_imp (defN_betaRel (.const c₂) (.const d₂) (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))
        (defN_eq (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩)))))
    have h2 := defN_imp (defN_le (k := 1) (.var 0) (.const a)) h
    exact def1_of_defN (by simpa [PExpr.eval, Fin.snoc] using h2)
  refine hdef.ind
    (fun _ v₁ v₂ b₁ b₂ => (m_beta_unique b₁ h0₁).trans (m_beta_unique b₂ h0₂).symm)
    (fun i ih hle v₁ v₂ b₁ b₂ => ?_) a ⟨0, by ring⟩ u₁ u₂ ha₁ ha₂
  have hlt : mLt i a := let ⟨t, et⟩ := hle; ⟨t, by rw [et]; ring⟩
  obtain ⟨w₁, hw₁, hw₁'⟩ := hs₁ i hlt
  obtain ⟨w₂, hw₂, hw₂'⟩ := hs₂ i hlt
  have hle' : mLe i a := let ⟨t, et⟩ := hle; ⟨t + 1, by rw [et]; ring⟩
  have hw : w₁ = w₂ := ih hle'
    w₁ w₂ hw₁ hw₂
  exact (m_beta_unique b₁ hw₁').trans (hw ▸ (m_beta_unique b₂ hw₂').symm)

noncomputable def mNum (a : M) : M := Classical.choose (mIsNum_total a)

lemma mIsNum_mNum (a : M) : mIsNum a (mNum a) := Classical.choose_spec (mIsNum_total a)
lemma mIsNum_eq_mNum {a u : M} : mIsNum a u ↔ u = mNum a :=
  ⟨fun h => mIsNum_unique h (mIsNum_mNum a), fun h => h ▸ mIsNum_mNum a⟩

@[simp] lemma mNum_zero : (mNum 0 : M) = mZeroC := mIsNum_unique (mIsNum_mNum 0) mIsNum_zero
@[simp] lemma mNum_succ (a : M) : mNum (a + 1) = mSuccC (mNum a) :=
  mIsNum_unique (mIsNum_mNum (a + 1)) (mIsNum_succ (mIsNum_mNum a))

@[simp] lemma mNum_ofNat (n : ℕ) : (mNum (mOfNat n) : M) = mOfNat (numeral n).code := by
  induction n with
  | zero => exact mNum_zero
  | succ n ih => dsimp only [mOfNat, numeral]; rw [mNum_succ, ih, mSuccC_ofNat]

/-! #### Trace characterizations for `mIsTerm, mNotInT, mIsForm, mNotFree, mSubstT, mSubstF, mProv` -/

def StepTerm (cur : M) (P : M → Prop) : Prop :=
  (∃ x : M, cur = mVarC x) ∨ cur = mZeroC ∨
  (∃ a : M, P a ∧ cur = mSuccC a) ∨
  (∃ a b : M, P a ∧ P b ∧ (cur = mAddC a b ∨ cur = mMulC a b))

def StepNotInT (x cur : M) (P : M → Prop) : Prop :=
  (∃ y : M, y ≠ x ∧ cur = mVarC y) ∨ cur = mZeroC ∨
  (∃ a : M, P a ∧ cur = mSuccC a) ∨
  (∃ a b : M, P a ∧ P b ∧ (cur = mAddC a b ∨ cur = mMulC a b))

def StepForm (cur : M) (P : M → Prop) : Prop :=
  cur = mBotC ∨
  (∃ a b : M, mIsTerm a ∧ mIsTerm b ∧ cur = mEqC a b) ∨
  (∃ a b : M, P a ∧ P b ∧ cur = mImpC a b) ∨
  (∃ y a : M, P a ∧ cur = mAllC y a)

def StepNotFree (x cur : M) (P : M → Prop) : Prop :=
  cur = mBotC ∨
  (∃ a b : M, mNotInT a x ∧ mNotInT b x ∧ cur = mEqC a b) ∨
  (∃ a b : M, P a ∧ P b ∧ cur = mImpC a b) ∨
  (∃ a : M, mIsForm a ∧ cur = mAllC x a) ∨
  (∃ y a : M, y ≠ x ∧ P a ∧ cur = mAllC y a)

def StepSubstT (x u cur : M) (P : M → Prop) : Prop :=
  cur = mPair (mVarC x) u ∨
  (∃ y : M, y ≠ x ∧ cur = mPair (mVarC y) (mVarC y)) ∨
  cur = mPair mZeroC mZeroC ∨
  (∃ a ra : M, P (mPair a ra) ∧ cur = mPair (mSuccC a) (mSuccC ra)) ∨
  (∃ a ra b rb : M, P (mPair a ra) ∧ P (mPair b rb) ∧
    (cur = mPair (mAddC a b) (mAddC ra rb) ∨ cur = mPair (mMulC a b) (mMulC ra rb)))

def StepSubstF (x u cur : M) (P : M → Prop) : Prop :=
  cur = mPair mBotC mBotC ∨
  (∃ a ra b rb : M, mSubstT a x u ra ∧ mSubstT b x u rb ∧
    cur = mPair (mEqC a b) (mEqC ra rb)) ∨
  (∃ a ra b rb : M, P (mPair a ra) ∧ P (mPair b rb) ∧
    cur = mPair (mImpC a b) (mImpC ra rb)) ∨
  (∃ a : M, mIsForm a ∧ cur = mPair (mAllC x a) (mAllC x a)) ∨
  (∃ y a : M, y ≠ x ∧ mNotFree a x ∧ cur = mPair (mAllC y a) (mAllC y a)) ∨
  (∃ y a ra : M, y ≠ x ∧ mNotInT u y ∧ P (mPair a ra) ∧
    cur = mPair (mAllC y a) (mAllC y ra))

def StepProv (cur : M) (P : M → Prop) : Prop :=
  mAxiom cur ∨
  (∃ a : M, P a ∧ P (mImpC a cur)) ∨
  (∃ x a : M, P a ∧ cur = mAllC x a)

@[simp] lemma eval_sApp2_notInT {k : ℕ} (a b : TExpr k) (v : Fin k → M) :
    (sApp2 sNotInT a b).eval v ↔ mNotInT (a.eval v) (b.eval v) :=
  (S1.eval_map sNotInT _ v).trans (Iff.of_eq (congrArg sNotInT.eval (funext fun _ => by split_ifs <;> rfl)))

@[simp] lemma eval_sApp2_notFree {k : ℕ} (a b : TExpr k) (v : Fin k → M) :
    (sApp2 sNotFree a b).eval v ↔ mNotFree (a.eval v) (b.eval v) :=
  (S1.eval_map sNotFree _ v).trans (Iff.of_eq (congrArg sNotFree.eval (funext fun _ => by split_ifs <;> rfl)))

@[simp] lemma eval_sApp4_substT {k : ℕ} (a b c d : TExpr k) (v : Fin k → M) :
    (sApp4 sSubstT a b c d).eval v ↔ mSubstT (a.eval v) (b.eval v) (c.eval v) (d.eval v) :=
  (S1.eval_map sSubstT _ v).trans (Iff.of_eq (congrArg sSubstT.eval (funext fun _ => by split_ifs <;> rfl)))

@[simp] lemma eval_sApp4_substF {k : ℕ} (a b c d : TExpr k) (v : Fin k → M) :
    (sApp4 sSubstF a b c d).eval v ↔ mSubstF (a.eval v) (b.eval v) (c.eval v) (d.eval v) :=
  (S1.eval_map sSubstF _ v).trans (Iff.of_eq (congrArg sSubstF.eval (funext fun _ => by split_ifs <;> rfl)))

@[simp] lemma eval_sApp2_isNum {k : ℕ} (a b : TExpr k) (v : Fin k → M) :
    (sApp2 sIsNum a b).eval v ↔ mIsNum (a.eval v) (b.eval v) :=
  (S1.eval_map sIsNum _ v).trans (Iff.of_eq (congrArg sIsNum.eval (funext fun _ => by split_ifs <;> rfl)))

@[simp] lemma eval_sApp1_isTerm {k : ℕ} (a : TExpr k) (v : Fin k → M) :
    (sApp1 sIsTerm a).eval v ↔ mIsTerm (a.eval v) := S1.eval_map sIsTerm _ v

@[simp] lemma eval_sApp1_isForm {k : ℕ} (a : TExpr k) (v : Fin k → M) :
    (sApp1 sIsForm a).eval v ↔ mIsForm (a.eval v) := S1.eval_map sIsForm _ v

@[simp] lemma eval_sApp1_axiom {k : ℕ} (a : TExpr k) (v : Fin k → M) :
    (sApp1 sAxiom a).eval v ↔ mAxiom (a.eval v) := S1.eval_map sAxiom _ v

@[simp] lemma eval_sApp1_prov {k : ℕ} (a : TExpr k) (v : Fin k → M) :
    (sApp1 sProv a).eval v ↔ mProv (a.eval v) := S1.eval_map sProv _ v

lemma mIsTerm_iff (t : M) : mIsTerm t ↔ mTrace StepTerm t := by
  simp [mIsTerm, sIsTerm, mkTrace, mTrace, StepTerm, S1.eval, TExpr.eval, tv, Fin.snoc,
    mVarC, mZeroC, mSuccC, mAddC, mMulC, mOfNat_one, mOfNat_one, mOfNat_zero]

lemma mNotInT_iff (t x : M) : mNotInT t x ↔ mTrace (StepNotInT x) t := by
  simp [mNotInT, sNotInT, mkTrace, mTrace, StepNotInT, S1.eval, TExpr.eval, tv, Fin.snoc,
    mVarC, mZeroC, mSuccC, mAddC, mMulC, mOfNat_one, mOfNat_one, mOfNat_zero]

lemma mIsForm_iff (f : M) : mIsForm f ↔ mTrace StepForm f := by
  simp +arith only [cast_eq, mIsForm, sIsForm, mkTrace, mTrace, StepForm, S1.eval, eval_sApp4_sBeta,
    eval_sApp2_sLt, eval_sApp1_isTerm, eval_eqP2, TExpr.eval, TExpr.eval_wk, tv, Fin.snoc,
    Fin.castLT_mk, Fin.val_last, ↓reduceDIte, mBotC, mEqC, mImpC, mAllC, mOfNat_one]

lemma mNotFree_iff (f x : M) : mNotFree f x ↔ mTrace (StepNotFree x) f := by
  simp +arith only [cast_eq, mNotFree, sNotFree, mkTrace, mTrace, StepNotFree, S1.eval, eval_sApp4_sBeta,
    eval_sApp2_sLt, eval_sApp2_sNe, eval_sApp2_notInT, eval_sApp1_isForm, eval_eqP2, TExpr.eval,
    TExpr.eval_wk, tv, Fin.snoc, Fin.castLT_mk, Fin.val_last, ↓reduceDIte, ↓reduceIte,
    mBotC, mEqC, mImpC, mAllC, mOfNat_one, one_ne_zero]

lemma mSubstT_iff (t x u r : M) : mSubstT t x u r ↔
    mIsTerm u ∧ mTrace (StepSubstT x u) (mPair t r) := by
  simp +arith only [cast_eq, mSubstT, sSubstT, mkTrace, mTrace, StepSubstT, S1.eval, eval_sApp1_isTerm,
    eval_sApp4_sBeta, eval_sApp2_sLt, eval_sApp2_sNe, eval_letP, eval_eqP, eval_eqPairOf2,
    TExpr.eval, TExpr.eval_wk, tv, Fin.snoc, Fin.castLT_mk, Fin.val_last, ↓reduceDIte, ↓reduceIte,
    mVarC, mZeroC, mSuccC, mAddC, mMulC, ← mPair_ofNat, mOfNat_one, mOfNat_zero]

lemma mSubstF_iff (f x u r : M) : mSubstF f x u r ↔
    mIsTerm u ∧ mTrace (StepSubstF x u) (mPair f r) := by
  simp +arith only [cast_eq, mSubstF, sSubstF, mkTrace, mTrace, StepSubstF, S1.eval, eval_sApp1_isTerm,
    eval_sApp1_isForm, eval_sApp2_notFree, eval_sApp2_notInT, eval_sApp4_substT,
    eval_sApp4_sBeta, eval_sApp2_sLt, eval_sApp2_sNe, eval_letP, eval_eqPairOf2,
    TExpr.eval, TExpr.eval_wk, tv, Fin.snoc, Fin.castLT_mk, Fin.val_last, ↓reduceDIte, ↓reduceIte,
    mBotC, mEqC, mImpC, mAllC, ← mPair_ofNat, mOfNat_one]

lemma mAxiom_iff (g : M) : mAxiom g ↔
    (∃ a b, mIsForm a ∧ mIsForm b ∧ g = mImpC a (mImpC b a)) ∨
    (∃ a b c, mIsForm a ∧ mIsForm b ∧ mIsForm c ∧
      g = mImpC (mImpC a (mImpC b c)) (mImpC (mImpC a b) (mImpC a c))) ∨
    (∃ a, mIsForm a ∧ g = mImpC (mNegC (mNegC a)) a) ∨
    (∃ x a t r, mSubstF a x t r ∧ g = mImpC (mAllC x a) r) ∨
    (∃ x a b, mIsForm a ∧ mIsForm b ∧
      g = mImpC (mAllC x (mImpC a b)) (mImpC (mAllC x a) (mAllC x b))) ∨
    (∃ x a, mNotFree a x ∧ g = mImpC a (mAllC x a)) ∨
    (∃ t, mIsTerm t ∧ g = mEqC t t) ∨
    (∃ x a t₁ t₂ r₁ r₂, mSubstF a x t₁ r₁ ∧ mSubstF a x t₂ r₂ ∧
      g = mImpC (mEqC t₁ t₂) (mImpC r₁ r₂)) ∨
    g = mOfNat axSuccNeZero.code ∨ g = mOfNat axSuccInj.code ∨
    g = mOfNat axAddZero.code ∨ g = mOfNat axAddSucc.code ∨
    g = mOfNat axMulZero.code ∨ g = mOfNat axMulSucc.code ∨
    (∃ x a a0 as, mSubstF a x mZeroC a0 ∧ mSubstF a x (mSuccC (mVarC x)) as ∧
      g = mImpC a0 (mImpC (mAllC x (mImpC a as)) (mAllC x a))) := by
  simp +arith only [cast_eq, mAxiom, sAxiom, letEqC, letImpC, letAllC, letNegC, S1.eval,
    eval_sApp1_isForm, eval_sApp1_isTerm, eval_sApp2_notFree, eval_sApp4_substF,
    eval_letTag2, eval_letP, eval_eqP2, TExpr.eval, tv, Fin.snoc, Fin.castLT_mk,
    ↓reduceDIte, mEqC, mImpC, mAllC, mNegC, mBotC, mZeroC, mSuccC, mVarC,
    mOfNat_zero]

lemma mProv_iff (f : M) : mProv f ↔ mTrace StepProv f := by
  simp +arith only [cast_eq, mProv, sProv, mkTrace, mTrace, StepProv, letImpC, S1.eval, eval_sApp1_axiom,
    eval_sApp4_sBeta, eval_sApp2_sLt, eval_letTag2, eval_eqP2, TExpr.eval, TExpr.eval_wk, tv,
    Fin.snoc, Fin.castLT_mk, Fin.val_last, ↓reduceDIte, mImpC, mAllC, mOfNat_one]

/-! #### Closure constructors for the 7 trace predicates -/

lemma stepTerm_mono : ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → StepTerm z P → StepTerm z Q := by
  rintro z P Q h (h1 | h1 | ⟨a, ha, e⟩ | ⟨a, b, ha, hb, e⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h a ha, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, h a ha, h b hb, e⟩))

lemma mIsTerm_var (x : M) : mIsTerm (mVarC x) :=
  (mIsTerm_iff _).mpr (mTrace_base stepTerm_mono (Or.inl ⟨x, rfl⟩))
lemma mIsTerm_zero : mIsTerm (mZeroC : M) :=
  (mIsTerm_iff _).mpr (mTrace_base stepTerm_mono (Or.inr (Or.inl rfl)))
lemma mIsTerm_succ {a : M} (ha : mIsTerm a) : mIsTerm (mSuccC a) :=
  (mIsTerm_iff _).mpr (mTrace_step1 stepTerm_mono ((mIsTerm_iff _).mp ha)
    fun _ pa => Or.inr (Or.inr (Or.inl ⟨a, pa, rfl⟩)))
lemma mIsTerm_add {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) : mIsTerm (mAddC a b) :=
  (mIsTerm_iff _).mpr (mTrace_step2 stepTerm_mono ((mIsTerm_iff _).mp ha) ((mIsTerm_iff _).mp hb)
    fun _ pa pb => Or.inr (Or.inr (Or.inr ⟨a, b, pa, pb, Or.inl rfl⟩)))
lemma mIsTerm_mul {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) : mIsTerm (mMulC a b) :=
  (mIsTerm_iff _).mpr (mTrace_step2 stepTerm_mono ((mIsTerm_iff _).mp ha) ((mIsTerm_iff _).mp hb)
    fun _ pa pb => Or.inr (Or.inr (Or.inr ⟨a, b, pa, pb, Or.inr rfl⟩)))

lemma stepNotInT_mono (x : M) :
    ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → StepNotInT x z P → StepNotInT x z Q := by
  rintro z P Q h (h1 | h1 | ⟨a, ha, e⟩ | ⟨a, b, ha, hb, e⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h a ha, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, h a ha, h b hb, e⟩))

lemma mNotInT_var {y x : M} (h : y ≠ x) : mNotInT (mVarC y) x :=
  (mNotInT_iff _ _).mpr (mTrace_base (stepNotInT_mono x) (Or.inl ⟨y, h, rfl⟩))
lemma mNotInT_zero (x : M) : mNotInT mZeroC x :=
  (mNotInT_iff _ _).mpr (mTrace_base (stepNotInT_mono x) (Or.inr (Or.inl rfl)))
lemma mNotInT_succ {a x : M} (ha : mNotInT a x) : mNotInT (mSuccC a) x :=
  (mNotInT_iff _ _).mpr (mTrace_step1 (stepNotInT_mono x) ((mNotInT_iff _ _).mp ha)
    fun _ pa => Or.inr (Or.inr (Or.inl ⟨a, pa, rfl⟩)))
lemma mNotInT_add {a b x : M} (ha : mNotInT a x) (hb : mNotInT b x) : mNotInT (mAddC a b) x :=
  (mNotInT_iff _ _).mpr (mTrace_step2 (stepNotInT_mono x) ((mNotInT_iff _ _).mp ha)
    ((mNotInT_iff _ _).mp hb) fun _ pa pb => Or.inr (Or.inr (Or.inr ⟨a, b, pa, pb, Or.inl rfl⟩)))
lemma mNotInT_mul {a b x : M} (ha : mNotInT a x) (hb : mNotInT b x) : mNotInT (mMulC a b) x :=
  (mNotInT_iff _ _).mpr (mTrace_step2 (stepNotInT_mono x) ((mNotInT_iff _ _).mp ha)
    ((mNotInT_iff _ _).mp hb) fun _ pa pb => Or.inr (Or.inr (Or.inr ⟨a, b, pa, pb, Or.inr rfl⟩)))

lemma stepForm_mono : ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → StepForm z P → StepForm z Q := by
  rintro z P Q h (h1 | h1 | ⟨a, b, ha, hb, e⟩ | ⟨y, a, ha, e⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, h a ha, h b hb, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨y, a, h a ha, e⟩))

lemma mIsForm_bot : mIsForm (mBotC : M) :=
  (mIsForm_iff _).mpr (mTrace_base stepForm_mono (Or.inl rfl))
lemma mIsForm_eq {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) : mIsForm (mEqC a b) :=
  (mIsForm_iff _).mpr (mTrace_base stepForm_mono (Or.inr (Or.inl ⟨a, b, ha, hb, rfl⟩)))
lemma mIsForm_imp {a b : M} (ha : mIsForm a) (hb : mIsForm b) : mIsForm (mImpC a b) :=
  (mIsForm_iff _).mpr (mTrace_step2 stepForm_mono ((mIsForm_iff _).mp ha) ((mIsForm_iff _).mp hb)
    fun _ pa pb => Or.inr (Or.inr (Or.inl ⟨a, b, pa, pb, rfl⟩)))
lemma mIsForm_all (y : M) {a : M} (ha : mIsForm a) : mIsForm (mAllC y a) :=
  (mIsForm_iff _).mpr (mTrace_step1 stepForm_mono ((mIsForm_iff _).mp ha)
    fun _ pa => Or.inr (Or.inr (Or.inr ⟨y, a, pa, rfl⟩)))
lemma mIsForm_neg {a : M} (ha : mIsForm a) : mIsForm (mNegC a) := mIsForm_imp ha mIsForm_bot
lemma mIsForm_and {a b : M} (ha : mIsForm a) (hb : mIsForm b) : mIsForm (mAndC a b) :=
  mIsForm_neg (mIsForm_imp ha (mIsForm_neg hb))
lemma mIsForm_or {a b : M} (ha : mIsForm a) (hb : mIsForm b) : mIsForm (mOrC a b) :=
  mIsForm_imp (mIsForm_neg ha) hb
lemma mIsForm_ex (y : M) {a : M} (ha : mIsForm a) : mIsForm (mExC y a) :=
  mIsForm_neg (mIsForm_all y (mIsForm_neg ha))

lemma stepNotFree_mono (x : M) :
    ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → StepNotFree x z P → StepNotFree x z Q := by
  rintro z P Q h (h1 | h1 | ⟨a, b, ha, hb, e⟩ | h1 | ⟨y, a, hne, ha, e⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, h a ha, h b hb, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, hne, h a ha, e⟩)))

lemma mNotFree_bot (x : M) : mNotFree mBotC x :=
  (mNotFree_iff _ _).mpr (mTrace_base (stepNotFree_mono x) (Or.inl rfl))
lemma mNotFree_eq {a b x : M} (ha : mNotInT a x) (hb : mNotInT b x) : mNotFree (mEqC a b) x :=
  (mNotFree_iff _ _).mpr (mTrace_base (stepNotFree_mono x) (Or.inr (Or.inl ⟨a, b, ha, hb, rfl⟩)))
lemma mNotFree_imp {a b x : M} (ha : mNotFree a x) (hb : mNotFree b x) : mNotFree (mImpC a b) x :=
  (mNotFree_iff _ _).mpr (mTrace_step2 (stepNotFree_mono x) ((mNotFree_iff _ _).mp ha)
    ((mNotFree_iff _ _).mp hb) fun _ pa pb => Or.inr (Or.inr (Or.inl ⟨a, b, pa, pb, rfl⟩)))
lemma mNotFree_all_self (x : M) {a : M} (ha : mIsForm a) : mNotFree (mAllC x a) x :=
  (mNotFree_iff _ _).mpr (mTrace_base (stepNotFree_mono x)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩)))))
lemma mNotFree_all_ne {y x a : M} (hne : y ≠ x) (ha : mNotFree a x) : mNotFree (mAllC y a) x :=
  (mNotFree_iff _ _).mpr (mTrace_step1 (stepNotFree_mono x) ((mNotFree_iff _ _).mp ha)
    fun _ pa => Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, hne, pa, rfl⟩))))
lemma mNotFree_neg {a x : M} (ha : mNotFree a x) : mNotFree (mNegC a) x :=
  mNotFree_imp ha (mNotFree_bot x)

lemma stepSubstT_mono (x u : M) :
    ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → StepSubstT x u z P → StepSubstT x u z Q := by
  rintro z P Q h (h1 | h1 | h1 | ⟨a, ra, ha, e⟩ | ⟨a, ra, b, rb, ha, hb, e⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ra, h _ ha, e⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ra, b, rb, h _ ha, h _ hb, e⟩)))

lemma mSubstT_var_self (x : M) {u : M} (hu : mIsTerm u) : mSubstT (mVarC x) x u u :=
  (mSubstT_iff _ _ _ _).mpr ⟨hu, mTrace_base (stepSubstT_mono x u) (Or.inl rfl)⟩
lemma mSubstT_var_ne {y x u : M} (hne : y ≠ x) (hu : mIsTerm u) :
    mSubstT (mVarC y) x u (mVarC y) :=
  (mSubstT_iff _ _ _ _).mpr ⟨hu, mTrace_base (stepSubstT_mono x u) (Or.inr (Or.inl ⟨y, hne, rfl⟩))⟩
lemma mSubstT_zero (x : M) {u : M} (hu : mIsTerm u) : mSubstT mZeroC x u mZeroC :=
  (mSubstT_iff _ _ _ _).mpr ⟨hu, mTrace_base (stepSubstT_mono x u) (Or.inr (Or.inr (Or.inl rfl)))⟩
lemma mSubstT_succ {a ra x u : M} (ha : mSubstT a x u ra) :
    mSubstT (mSuccC a) x u (mSuccC ra) := by
  obtain ⟨hu, ta⟩ := (mSubstT_iff _ _ _ _).mp ha
  exact (mSubstT_iff _ _ _ _).mpr ⟨hu, mTrace_step1 (stepSubstT_mono x u) ta
    fun _ pa => Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ra, pa, rfl⟩)))⟩
lemma mSubstT_add {a ra b rb x u : M} (ha : mSubstT a x u ra) (hb : mSubstT b x u rb) :
    mSubstT (mAddC a b) x u (mAddC ra rb) := by
  obtain ⟨hu, ta⟩ := (mSubstT_iff _ _ _ _).mp ha
  obtain ⟨_, tb⟩ := (mSubstT_iff _ _ _ _).mp hb
  exact (mSubstT_iff _ _ _ _).mpr ⟨hu, mTrace_step2 (stepSubstT_mono x u) ta tb
    fun _ pa pb => Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ra, b, rb, pa, pb, Or.inl rfl⟩)))⟩
lemma mSubstT_mul {a ra b rb x u : M} (ha : mSubstT a x u ra) (hb : mSubstT b x u rb) :
    mSubstT (mMulC a b) x u (mMulC ra rb) := by
  obtain ⟨hu, ta⟩ := (mSubstT_iff _ _ _ _).mp ha
  obtain ⟨_, tb⟩ := (mSubstT_iff _ _ _ _).mp hb
  exact (mSubstT_iff _ _ _ _).mpr ⟨hu, mTrace_step2 (stepSubstT_mono x u) ta tb
    fun _ pa pb => Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ra, b, rb, pa, pb, Or.inr rfl⟩)))⟩

lemma defN_of_iff {k : ℕ} {P Q : (Fin k → M) → Prop} (hP : DefN P) (h : ∀ v, P v ↔ Q v) :
    DefN Q := by
  have : P = Q := funext fun v => propext (h v)
  exact this ▸ hP

def PExpr.wkN {k : ℕ} : ∀ (j : ℕ), PExpr M k → PExpr M (k + j)
  | 0, e => e
  | j + 1, e => (e.wkN j).wk

lemma PExpr.eval_wkN {k : ℕ} (j : ℕ) (e : PExpr M k) (u : Fin (k + j) → M) :
    (e.wkN j).eval u = e.eval (fun i => u ⟨i.1, by omega⟩) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    conv_lhs => rw [show u = Fin.snoc (Fin.init u) (u (Fin.last (k + j))) from
      (Fin.snoc_init_self u).symm]
    dsimp only [PExpr.wkN]; rw [PExpr.wk_eval, ih]; rfl

lemma defN_s1 {k : ℕ} {j : ℕ} (s : S1 j) (es : Fin j → PExpr M k) :
    DefN (k := k) (fun v => s.eval (fun i => (es i).eval v)) := by
  have haux : ∀ (r : ℕ) (fs : Fin r → PExpr M k) (P : (Fin (k + r) → M) → Prop),
      DefN (k := k + r) P →
      DefN (k := k) (fun v => P (fun t => if h : t.1 < k then v ⟨t.1, h⟩
        else (fs ⟨t.1 - k, by omega⟩).eval v)) := by
    intro r; induction r with
    | zero =>
      intro _ P hP
      exact defN_of_iff hP fun v => Iff.of_eq (congrArg P (funext fun t => by simp [t.2]))
    | succ r ih =>
      intro fs P hP
      have hP' : DefN (k := k + r + 1) P := hP
      have hstep : DefN (k := k + r) (fun u =>
          P (Fin.snoc u ((fs (Fin.last r)).eval (fun i => u ⟨i.1, by omega⟩)))) :=
        defN_of_iff (defN_ex (defN_and (defN_eq (k := k + r + 1) (.var (Fin.last (k + r)))
          ((fs (Fin.last r)).wkN r).wk) hP')) (fun u => by
            simp [PExpr.eval, PExpr.eval_wkN])
      refine defN_of_iff (ih (Fin.init fs) _ hstep) fun v => Iff.of_eq (congrArg P (funext fun t => ?_))
      have htr := t.2
      by_cases ht : t.1 < k + r
      · rw [show t = (⟨t.1, ht⟩ : Fin (k + r)).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        dsimp only [Fin.val_castSucc, Fin.init]
        split_ifs <;> rfl
      · have hte : t.1 = k + r := by have : t.1 < k + (r + 1) := htr; omega
        have hnk : ¬ k + r < k := by omega
        rw [show t = ⟨k + r, by omega⟩ from Fin.ext hte]; simp only [Fin.snoc, Nat.add_eq, show ¬ k + r < k + r by omega, ↓reduceDIte, cast_eq]
        simp only [hnk, ↓reduceDIte]
        have hv : (fun i : Fin k => if h : i.1 < k then v ⟨i.1, h⟩
            else (Fin.init fs ⟨i.1 - k, by omega⟩).eval v) = v :=
          funext fun i => by simp [i.2]
        rw [hv]
        exact congrArg (fun idx => (fs idx).eval v) (Fin.ext (show k + r - k = r by omega).symm)
  have hbase : DefN (M := M) (k := k + j) (fun w => s.eval (fun i => w ⟨k + i.1, by omega⟩)) :=
    ⟨s.toF k, fun _ => 0, fun w => ((s.holds_toF k _).trans (Iff.of_eq (congrArg s.eval
      (funext fun i => dif_pos (show k + i.1 < k + j by omega))))).symm⟩
  refine defN_of_iff (haux j es (fun w => s.eval (fun i => w ⟨k + i.1, by omega⟩)) hbase)
    fun v => Iff.of_eq (congrArg s.eval (funext fun i => ?_))
  have hnk : ¬ k + i.1 < k := by omega
  simp only [hnk, ↓reduceDIte]
  exact congrArg (fun idx => (es idx).eval v) (Fin.ext (show k + i.1 - k = i.1 by omega))

lemma defN_mIsNum {k : ℕ} (a u : PExpr M k) : DefN (fun v => mIsNum (a.eval v) (u.eval v)) :=
  defN_of_iff (defN_s1 sIsNum fun i => if i.1 = 0 then a else u) fun _ =>
    Iff.of_eq (congrArg sIsNum.eval (funext fun _ => by split_ifs <;> rfl))

lemma defN_mSubstT {k : ℕ} (t x u r : PExpr M k) :
    DefN (fun v => mSubstT (t.eval v) (x.eval v) (u.eval v) (r.eval v)) :=
  defN_of_iff (defN_s1 sSubstT fun i =>
    if i.1 = 0 then t else if i.1 = 1 then x else if i.1 = 2 then u else r) fun _ =>
    Iff.of_eq (congrArg sSubstT.eval (funext fun _ => by split_ifs <;> rfl))

lemma defN_mSubstF {k : ℕ} (f x u r : PExpr M k) :
    DefN (fun v => mSubstF (f.eval v) (x.eval v) (u.eval v) (r.eval v)) :=
  defN_of_iff (defN_s1 sSubstF fun i =>
    if i.1 = 0 then f else if i.1 = 1 then x else if i.1 = 2 then u else r) fun _ =>
    Iff.of_eq (congrArg sSubstF.eval (funext fun _ => by split_ifs <;> rfl))

lemma defN_mProv {k : ℕ} (f : PExpr M k) : DefN (fun v => mProv (f.eval v)) :=
  defN_s1 sProv fun _ => f

lemma defN_mNotFree {k : ℕ} (f x : PExpr M k) : DefN (fun v => mNotFree (f.eval v) (x.eval v)) :=
  defN_of_iff (defN_s1 sNotFree fun i => if i.1 = 0 then f else x) fun _ =>
    Iff.of_eq (congrArg sNotFree.eval (funext fun _ => by split_ifs <;> rfl))

lemma defN_mIsForm {k : ℕ} (f : PExpr M k) : DefN (fun v => mIsForm (f.eval v)) :=
  defN_s1 sIsForm fun _ => f

lemma defN_mIsTerm {k : ℕ} (t : PExpr M k) : DefN (fun v => mIsTerm (t.eval v)) :=
  defN_s1 sIsTerm fun _ => t

lemma defN_mNotInT {k : ℕ} (t x : PExpr M k) : DefN (fun v => mNotInT (t.eval v) (x.eval v)) :=
  defN_of_iff (defN_s1 sNotInT fun i => if i.1 = 0 then t else x) fun _ =>
    Iff.of_eq (congrArg sNotInT.eval (funext fun _ => by split_ifs <;> rfl))

lemma defN_mPair {k : ℕ} (a b p : PExpr M k) :
    DefN (fun v => p.eval v = mPair (a.eval v) (b.eval v)) :=
  defN_of_iff (defN_or (defN_and (defN_lt a b) (defN_eq p (.add (.mul b b) a)))
    (defN_and (defN_le b a) (defN_eq p (.add (.add (.mul a a) a) b))))
    fun v => (mPair_spec (a.eval v) (b.eval v) (p.eval v)).symm

lemma mIsTerm_mNum (a : M) : mIsTerm (mNum a) := by
  have hd : Def1 (fun z : M => mIsTerm (mNum z)) := def1_of_defN (by
    have h := defN_ex (defN_and (defN_mIsNum (M := M) (k := 2) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_mIsTerm (.var ⟨1, by omega⟩)))
    exact defN_of_iff h fun v => by
      have h0 : ∀ c0 : M, Fin.snoc (α := fun _ => M) v c0 ⟨0, by omega⟩ = v 0 := fun c0 => snoc_lt v c0 0 _ (by omega)
      have h1 : ∀ c0 : M, Fin.snoc (α := fun _ => M) v c0 ⟨1, by omega⟩ = c0 := fun c0 => snoc_eq_last v c0 _
      dsimp only [PExpr.eval]; simp only [h0, h1, mIsNum_eq_mNum, exists_eq_left])
  exact hd.ind (by rw [mNum_zero]; exact mIsTerm_zero)
    (fun _ ih => by rw [mNum_succ]; exact mIsTerm_succ ih) a

lemma mNotInT_mNum (a y : M) : mNotInT (mNum a) y := by
  have hd : Def1 (fun z : M => mNotInT (mNum z) y) := def1_of_defN (by
    have h := defN_ex (defN_and (defN_mIsNum (k := 2) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_mNotInT (.var ⟨1, by omega⟩) (.const y)))
    exact defN_of_iff h fun v => by
      have h0 : ∀ c0 : M, Fin.snoc (α := fun _ => M) v c0 ⟨0, by omega⟩ = v 0 := fun c0 => snoc_lt v c0 0 _ (by omega)
      have h1 : ∀ c0 : M, Fin.snoc (α := fun _ => M) v c0 ⟨1, by omega⟩ = c0 := fun c0 => snoc_eq_last v c0 _
      dsimp only [PExpr.eval]; simp only [h0, h1, mIsNum_eq_mNum, exists_eq_left])
  exact hd.ind (by rw [mNum_zero]; exact mNotInT_zero y)
    (fun _ ih => by rw [mNum_succ]; exact mNotInT_succ ih) a

lemma mIsTerm_of_notInT {t x : M} (ht : mNotInT t x) : mIsTerm t := by
  obtain ⟨c, d, n, hnt, hall⟩ := (mNotInT_iff t x).mp ht
  have hdef : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
      ∀ cur, mBetaRel c d (v 0) cur → mIsTerm cur) := by
    have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (defN_mIsTerm (.var ⟨1, by omega⟩)))
    exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
  exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mIsTerm cur) hdef (fun k ih hk cur hcur => by
    obtain ⟨cur', hcur', hs⟩ := hall k hk; rw [m_beta_unique hcur hcur']
    rcases hs with ⟨y, _, rfl⟩ | rfl | ⟨a, ⟨j, hj, hbj⟩, rfl⟩ |
        ⟨a, b, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl | rfl⟩
    · exact mIsTerm_var y
    · exact mIsTerm_zero
    · exact mIsTerm_succ (ih j hj (mLt_trans hj hk) a hbj)
    · exact mIsTerm_add (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂)
    · exact mIsTerm_mul (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂))
    n ⟨0, by ring⟩ t hnt

lemma mIsForm_of_notFree {f x : M} (hf : mNotFree f x) : mIsForm f := by
  obtain ⟨c, d, n, hnf, hall⟩ := (mNotFree_iff f x).mp hf
  have hdef : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
      ∀ cur, mBetaRel c d (v 0) cur → mIsForm cur) := by
    have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) (defN_mIsForm (.var ⟨1, by omega⟩)))
    exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
  exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mIsForm cur) hdef (fun k ih hk cur hcur => by
    obtain ⟨cur', hcur', hs⟩ := hall k hk; rw [m_beta_unique hcur hcur']
    rcases hs with rfl | ⟨a, b, ha, hb, rfl⟩ |
        ⟨a, b, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl⟩ | ⟨a, ha, rfl⟩ |
        ⟨y, a, _, ⟨j, hj, hbj⟩, rfl⟩
    · exact mIsForm_bot
    · exact mIsForm_eq (mIsTerm_of_notInT ha) (mIsTerm_of_notInT hb)
    · exact mIsForm_imp (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂)
    · exact mIsForm_all x ha
    · exact mIsForm_all y (ih j hj (mLt_trans hj hk) a hbj))
    n ⟨0, by ring⟩ f hnf

lemma mSubstT_of_notInT {t x u : M} (ht : mNotInT t x) (hu : mIsTerm u) : mSubstT t x u t := by
  obtain ⟨c, d, n, hnt, hall⟩ := (mNotInT_iff t x).mp ht
  have hdef : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
      ∀ cur, mBetaRel c d (v 0) cur → mSubstT cur x u cur) := by
    have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_mSubstT (.var ⟨1, by omega⟩) (.const x) (.const u) (.var ⟨1, by omega⟩)))
    exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
  exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mSubstT cur x u cur) hdef (fun k ih hk cur hcur => by
    obtain ⟨cur', hcur', hs⟩ := hall k hk; rw [m_beta_unique hcur hcur']
    rcases hs with ⟨y, hne, rfl⟩ | rfl | ⟨a, ⟨j, hj, hbj⟩, rfl⟩ |
        ⟨a, b, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl | rfl⟩
    · exact mSubstT_var_ne hne hu
    · exact mSubstT_zero x hu
    · exact mSubstT_succ (ih j hj (mLt_trans hj hk) a hbj)
    · exact mSubstT_add (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂)
    · exact mSubstT_mul (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂))
    n ⟨0, by ring⟩ t hnt

lemma mSubstT_self {t : M} (ht : mIsTerm t) (x : M) : mSubstT t x (mVarC x) t := by
  obtain ⟨c, d, n, hnt, hall⟩ := (mIsTerm_iff t).mp ht
  have hdef : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
      ∀ cur, mBetaRel c d (v 0) cur → mSubstT cur x (mVarC x) cur) := by
    have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_mSubstT (.var ⟨1, by omega⟩) (.const x) (.const (mVarC x)) (.var ⟨1, by omega⟩)))
    exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
  have hx := mIsTerm_var x
  exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mSubstT cur x (mVarC x) cur) hdef (fun k ih hk cur hcur => by
    obtain ⟨cur', hcur', hs⟩ := hall k hk; rw [m_beta_unique hcur hcur']
    rcases hs with ⟨y, rfl⟩ | rfl | ⟨a, ⟨j, hj, hbj⟩, rfl⟩ |
        ⟨a, b, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl | rfl⟩
    · by_cases hyx : y = x
      · subst hyx; exact mSubstT_var_self y hx
      · exact mSubstT_var_ne hyx hx
    · exact mSubstT_zero x hx
    · exact mSubstT_succ (ih j hj (mLt_trans hj hk) a hbj)
    · exact mSubstT_add (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂)
    · exact mSubstT_mul (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂))
    n ⟨0, by ring⟩ t hnt

lemma stepSubstF_mono (x u : M) :
    ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → StepSubstF x u z P → StepSubstF x u z Q := by
  rintro z P Q h (h1 | h1 | ⟨a, ra, b, rb, ha, hb, e⟩ | h1 | h1 | ⟨y, a, ra, h1, h2, ha, e⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ra, b, rb, h _ ha, h _ hb, e⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, ra, h1, h2, h _ ha, e⟩))))

lemma mSubstF_bot (x : M) {u : M} (hu : mIsTerm u) : mSubstF mBotC x u mBotC :=
  (mSubstF_iff _ _ _ _).mpr ⟨hu, mTrace_base (stepSubstF_mono x u) (Or.inl rfl)⟩
lemma mSubstF_eq {a ra b rb x u : M} (ha : mSubstT a x u ra) (hb : mSubstT b x u rb) :
    mSubstF (mEqC a b) x u (mEqC ra rb) :=
  (mSubstF_iff _ _ _ _).mpr ⟨((mSubstT_iff _ _ _ _).mp ha).1,
    mTrace_base (stepSubstF_mono x u) (Or.inr (Or.inl ⟨a, ra, b, rb, ha, hb, rfl⟩))⟩
lemma mSubstF_imp {a ra b rb x u : M} (ha : mSubstF a x u ra) (hb : mSubstF b x u rb) :
    mSubstF (mImpC a b) x u (mImpC ra rb) := by
  obtain ⟨hu, ta⟩ := (mSubstF_iff _ _ _ _).mp ha
  obtain ⟨_, tb⟩ := (mSubstF_iff _ _ _ _).mp hb
  exact (mSubstF_iff _ _ _ _).mpr ⟨hu, mTrace_step2 (stepSubstF_mono x u) ta tb
    fun _ pa pb => Or.inr (Or.inr (Or.inl ⟨a, ra, b, rb, pa, pb, rfl⟩))⟩
lemma mSubstF_all_self (x : M) {a u : M} (ha : mIsForm a) (hu : mIsTerm u) :
    mSubstF (mAllC x a) x u (mAllC x a) :=
  (mSubstF_iff _ _ _ _).mpr ⟨hu, mTrace_base (stepSubstF_mono x u)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))))⟩
lemma mSubstF_all_notFree {y x a u : M} (hne : y ≠ x) (ha : mNotFree a x) (hu : mIsTerm u) :
    mSubstF (mAllC y a) x u (mAllC y a) :=
  (mSubstF_iff _ _ _ _).mpr ⟨hu, mTrace_base (stepSubstF_mono x u)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, a, hne, ha, rfl⟩)))))⟩
lemma mSubstF_all_ne {y x a ra u : M} (hne : y ≠ x) (huy : mNotInT u y) (ha : mSubstF a x u ra) :
    mSubstF (mAllC y a) x u (mAllC y ra) := by
  obtain ⟨hu, ta⟩ := (mSubstF_iff _ _ _ _).mp ha
  exact (mSubstF_iff _ _ _ _).mpr ⟨hu, mTrace_step1 (stepSubstF_mono x u) ta
    fun _ pa => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y, a, ra, hne, huy, pa, rfl⟩))))⟩
lemma mSubstF_neg {a ra x u : M} (ha : mSubstF a x u ra) : mSubstF (mNegC a) x u (mNegC ra) :=
  mSubstF_imp ha (mSubstF_bot x ((mSubstF_iff _ _ _ _).mp ha).1)
lemma mSubstF_and {a ra b rb x u : M} (ha : mSubstF a x u ra) (hb : mSubstF b x u rb) :
    mSubstF (mAndC a b) x u (mAndC ra rb) :=
  mSubstF_neg (mSubstF_imp ha (mSubstF_neg hb))
lemma mSubstF_or {a ra b rb x u : M} (ha : mSubstF a x u ra) (hb : mSubstF b x u rb) :
    mSubstF (mOrC a b) x u (mOrC ra rb) :=
  mSubstF_imp (mSubstF_neg ha) hb
lemma mSubstF_ex_ne {y x a ra u : M} (hne : y ≠ x) (huy : mNotInT u y) (ha : mSubstF a x u ra) :
    mSubstF (mExC y a) x u (mExC y ra) :=
  mSubstF_neg (mSubstF_all_ne hne huy (mSubstF_neg ha))

lemma mSubstF_of_notFree {f x u : M} (hf : mNotFree f x) (hu : mIsTerm u) : mSubstF f x u f := by
  obtain ⟨c, d, n, hnf, hall⟩ := (mNotFree_iff f x).mp hf
  have hdef : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
      ∀ cur, mBetaRel c d (v 0) cur → mSubstF cur x u cur) := by
    have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_mSubstF (.var ⟨1, by omega⟩) (.const x) (.const u) (.var ⟨1, by omega⟩)))
    exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
  exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mSubstF cur x u cur) hdef (fun k ih hk cur hcur => by
    obtain ⟨cur', hcur', hs⟩ := hall k hk; rw [m_beta_unique hcur hcur']
    rcases hs with rfl | ⟨a, b, ha, hb, rfl⟩ |
        ⟨a, b, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl⟩ | ⟨a, ha, rfl⟩ |
        ⟨y, a, hne, ⟨j, hj, hbj⟩, rfl⟩
    · exact mSubstF_bot x hu
    · exact mSubstF_eq (mSubstT_of_notInT ha hu) (mSubstT_of_notInT hb hu)
    · exact mSubstF_imp (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂)
    · exact mSubstF_all_self x ha hu
    · have ha_nf : mNotFree a x := (mNotFree_iff a x).mpr
        ⟨c, d, j, hbj, fun idx hi => hall idx (mLt_of_lt_of_le hi (let ⟨t, et⟩ := hj; let ⟨t2, et2⟩ := hk; ⟨t + t2 + 1, by rw [et2, et]; ring⟩))⟩
      let _ := ih
      exact mSubstF_all_notFree hne ha_nf hu)
    n ⟨0, by ring⟩ f hnf

lemma mSubstF_self {f : M} (hf : mIsForm f) (x : M) : mSubstF f x (mVarC x) f := by
  obtain ⟨c, d, n, hnf, hall⟩ := (mIsForm_iff f).mp hf
  have hdef : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
      ∀ cur, mBetaRel c d (v 0) cur → mSubstF cur x (mVarC x) cur) := by
    have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_mSubstF (.var ⟨1, by omega⟩) (.const x) (.const (mVarC x)) (.var ⟨1, by omega⟩)))
    exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
  have hx := mIsTerm_var x
  exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mSubstF cur x (mVarC x) cur) hdef (fun k ih hk cur hcur => by
    obtain ⟨cur', hcur', hs⟩ := hall k hk; rw [m_beta_unique hcur hcur']
    rcases hs with rfl | ⟨a, b, ha, hb, rfl⟩ |
        ⟨a, b, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl⟩ | ⟨y, a, ⟨j, hj, hbj⟩, rfl⟩
    · exact mSubstF_bot x hx
    · exact mSubstF_eq (mSubstT_self ha x) (mSubstT_self hb x)
    · exact mSubstF_imp (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁) (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂)
    · by_cases hyx : y = x
      · subst hyx
        have ha_f : mIsForm a := (mIsForm_iff a).mpr ⟨c, d, j, hbj, fun idx hi =>
          hall idx (mLt_of_lt_of_le hi (let ⟨t, et⟩ := hj; let ⟨t2, et2⟩ := hk; ⟨t + t2 + 1, by rw [et2, et]; ring⟩))⟩
        exact mSubstF_all_self y ha_f hx
      · exact mSubstF_all_ne hyx (mNotInT_var (Ne.symm hyx)) (ih j hj (mLt_trans hj hk) a hbj))
    n ⟨0, by ring⟩ f hnf

/-! #### Standard syntax embeds into `mIsTerm, mNotInT, mIsForm, mNotFree, mSubstT, mSubstF`
and `mSubstF` is single-valued on standard formulas (giving the Diagonal Lemma) -/

lemma mIsTerm_code (t : Term) : mIsTerm (mOfNat t.code : M) := by
  induction t with
  | var x => rw [← mVarC_ofNat]; exact mIsTerm_var _
  | zero => exact mIsTerm_zero
  | succ t ih => rw [← mSuccC_ofNat]; exact mIsTerm_succ ih
  | add a b i1 i2 => rw [← mAddC_ofNat]; exact mIsTerm_add i1 i2
  | mul a b i1 i2 => rw [← mMulC_ofNat]; exact mIsTerm_mul i1 i2

lemma mNotInT_code {t : Term} {x : ℕ} (h : x ∉ t.vars) :
    mNotInT (mOfNat t.code : M) (mOfNat x) := by
  induction t with
  | var y =>
    rw [← mVarC_ofNat]; refine mNotInT_var ?_
    intro e; exact h (Finset.mem_singleton.mpr (mOfNat_injective e).symm)
  | zero => exact mNotInT_zero _
  | succ _ ih => rw [← mSuccC_ofNat]; exact mNotInT_succ (ih h)
  | add _ _ i1 i2 =>
    rw [← mAddC_ofNat]; simp only [Term.vars, Finset.mem_union, not_or] at h
    exact mNotInT_add (i1 h.1) (i2 h.2)
  | mul _ _ i1 i2 =>
    rw [← mMulC_ofNat]; simp only [Term.vars, Finset.mem_union, not_or] at h
    exact mNotInT_mul (i1 h.1) (i2 h.2)

lemma mIsForm_code (φ : Formula) : mIsForm (mOfNat φ.code : M) := by
  induction φ with
  | bot => exact mIsForm_bot
  | eq a b => rw [← mEqC_ofNat]; exact mIsForm_eq (mIsTerm_code a) (mIsTerm_code b)
  | imp a b i1 i2 => rw [← mImpC_ofNat]; exact mIsForm_imp i1 i2
  | all y a ih => rw [← mAllC_ofNat]; exact mIsForm_all _ ih

lemma mNotFree_code {φ : Formula} {x : ℕ} (h : x ∉ φ.freeVars) :
    mNotFree (mOfNat φ.code : M) (mOfNat x) := by
  induction φ with
  | bot => exact mNotFree_bot _
  | eq a b =>
    rw [← mEqC_ofNat]; simp only [Formula.freeVars, Finset.mem_union, not_or] at h
    exact mNotFree_eq (mNotInT_code h.1) (mNotInT_code h.2)
  | imp a b i1 i2 =>
    rw [← mImpC_ofNat]; simp only [Formula.freeVars, Finset.mem_union, not_or] at h
    exact mNotFree_imp (i1 h.1) (i2 h.2)
  | all y a ih =>
    rw [← mAllC_ofNat]
    by_cases hyx : y = x
    · subst hyx; exact mNotFree_all_self _ (mIsForm_code a)
    · refine mNotFree_all_ne (by simp [hyx]) (ih fun hm => h (Finset.mem_erase.mpr ⟨Ne.symm hyx, hm⟩))

lemma mSubstT_code (t : Term) (x : ℕ) (u : Term) :
    mSubstT (mOfNat t.code : M) (mOfNat x) (mOfNat u.code) (mOfNat (t.subst x u).code) := by
  have hu := mIsTerm_code (M := M) u
  induction t with
  | var y =>
    by_cases h : y = x
    · subst h; simp only [Term.subst, ↓reduceIte, ← mVarC_ofNat]; exact mSubstT_var_self _ hu
    · simp only [Term.subst, h, ↓reduceIte, ← mVarC_ofNat]; exact mSubstT_var_ne (by simp [h]) hu
  | zero => exact mSubstT_zero _ hu
  | succ _ ih => simp only [Term.subst, ← mSuccC_ofNat]; exact mSubstT_succ ih
  | add _ _ i1 i2 => simp only [Term.subst, ← mAddC_ofNat]; exact mSubstT_add i1 i2
  | mul _ _ i1 i2 => simp only [Term.subst, ← mMulC_ofNat]; exact mSubstT_mul i1 i2

lemma mSubstF_code {φ : Formula} {x : ℕ} {u : Term} (hs : φ.Substitutable x u) :
    mSubstF (mOfNat φ.code : M) (mOfNat x) (mOfNat u.code) (mOfNat (φ.subst x u).code) := by
  have hu := mIsTerm_code (M := M) u
  induction φ with
  | bot => exact mSubstF_bot _ hu
  | eq a b => simp only [Formula.subst, ← mEqC_ofNat]; exact mSubstF_eq (mSubstT_code a x u) (mSubstT_code b x u)
  | imp _ _ i1 i2 => simp only [Formula.subst, ← mImpC_ofNat]; exact mSubstF_imp (i1 hs.1) (i2 hs.2)
  | all y a ih =>
    by_cases hyx : y = x
    · subst hyx; simp only [Formula.subst, ↓reduceIte, ← mAllC_ofNat]
      exact mSubstF_all_self _ (mIsForm_code a) hu
    · rcases hs with h | hnf | ⟨huy, ha⟩
      · exact (hyx h).elim
      · simp only [Formula.subst, hyx, ↓reduceIte, subst_not_free hnf, ← mAllC_ofNat]
        exact mSubstF_all_notFree (by simp [hyx]) (mNotFree_code hnf) hu
      · simp only [Formula.subst, hyx, ↓reduceIte, ← mAllC_ofNat]
        exact mSubstF_all_ne (by simp [hyx]) (mNotInT_code huy) (ih ha)

/-- Uniqueness of `mSubstT` on every standard term `t : Term` (5-line structural induction.). -/
lemma mSubstT_code_unique (t : Term) (x : ℕ) (u : Term) {r : M}
    (h : mSubstT (mOfNat t.code : M) (mOfNat x) (mOfNat u.code) r) :
    r = mOfNat (t.subst x u).code := by
  have tag_ne : ∀ {i j : ℕ} {a b : M}, i ≠ j →
      mPair (mOfNat i : M) a = mPair (mOfNat j) b → False :=
    fun hne he => hne (mOfNat_injective (mPair_inj he).1)
  have unpack : ∀ {t' r' : M}, mSubstT t' (mOfNat x) (mOfNat u.code) r' →
      StepSubstT (mOfNat x) (mOfNat u.code) (mPair t' r')
        (fun p => mTrace (StepSubstT (mOfNat x) (mOfNat u.code)) p) := by
    intro t' r' hs
    obtain ⟨_, c, d, n, hn, hall⟩ := (mSubstT_iff _ _ _ _).mp hs
    obtain ⟨cur, hcur, hst⟩ := hall n ⟨0, by ring⟩
    rw [← m_beta_unique hn hcur] at hst
    exact stepSubstT_mono _ _ _ _ _ (fun p ⟨j, hj, hbj⟩ =>
      ⟨c, d, j, hbj, fun idx hi =>
        hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj; ⟨k + 1, by rw [ek]; ring⟩))⟩) hst
  have hu := mIsTerm_code (M := M) u
  have tag0 : (0 : M) = mOfNat 0 := rfl
  induction t generalizing r with
  | var y =>
    rw [← mVarC_ofNat] at h
    rcases unpack h with e | ⟨z, hne, e⟩ | e | ⟨a, ra, _, e⟩ | ⟨a, ra, b, rb, _, _, e | e⟩
    · rcases mPair_inj e with ⟨e1, rfl⟩
      have : y = x := mOfNat_injective (mPair_inj e1).2
      simp [Term.subst, this]
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj e1 with ⟨_, rfl⟩
      have hyx : y ≠ x := fun hy => hne (congrArg mOfNat hy)
      simp [Term.subst, hyx, mVarC_ofNat]
    · exact (tag_ne (by omega) ((mPair_inj e).1.trans mZeroC_eq)).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
  | zero =>
    rcases unpack h with e | ⟨z, _, e⟩ | e | ⟨a, ra, _, e⟩ | ⟨a, ra, b, rb, _, _, e | e⟩
    · exact (tag_ne (by omega) (mZeroC_eq.symm.trans (mPair_inj e).1)).elim
    · exact (tag_ne (by omega) (mZeroC_eq.symm.trans (mPair_inj e).1)).elim
    · exact (mPair_inj e).2
    · exact (tag_ne (by omega) (mZeroC_eq.symm.trans (mPair_inj e).1)).elim
    · exact (tag_ne (by omega) (mZeroC_eq.symm.trans (mPair_inj e).1)).elim
    · exact (tag_ne (by omega) (mZeroC_eq.symm.trans (mPair_inj e).1)).elim
  | succ t ih =>
    rw [← mSuccC_ofNat] at h
    rcases unpack h with e | ⟨z, _, e⟩ | e | ⟨a, ra, ha, e⟩ | ⟨a, ra, b, rb, _, _, e | e⟩
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) ((mPair_inj e).1.trans mZeroC_eq)).elim
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj e1 with ⟨_, rfl⟩
      rw [ih ((mSubstT_iff _ _ _ _).mpr ⟨hu, ha⟩), mSuccC_ofNat]; rfl
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
  | add t₁ t₂ i1 i2 =>
    rw [← mAddC_ofNat] at h
    rcases unpack h with e | ⟨z, _, e⟩ | e | ⟨a, ra, _, e⟩ | ⟨a, ra, b, rb, ha, hb, e | e⟩
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) ((mPair_inj e).1.trans mZeroC_eq)).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj (mPair_inj e1).2 with ⟨rfl, rfl⟩
      rw [i1 ((mSubstT_iff _ _ _ _).mpr ⟨hu, ha⟩),
          i2 ((mSubstT_iff _ _ _ _).mpr ⟨hu, hb⟩), mAddC_ofNat]; rfl
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
  | mul t₁ t₂ i1 i2 =>
    rw [← mMulC_ofNat] at h
    rcases unpack h with e | ⟨z, _, e⟩ | e | ⟨a, ra, _, e⟩ | ⟨a, ra, b, rb, ha, hb, e | e⟩
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) ((mPair_inj e).1.trans mZeroC_eq)).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj (mPair_inj e1).2 with ⟨rfl, rfl⟩
      rw [i1 ((mSubstT_iff _ _ _ _).mpr ⟨hu, ha⟩),
          i2 ((mSubstT_iff _ _ _ _).mpr ⟨hu, hb⟩), mMulC_ofNat]; rfl

/-- Uniqueness of `mSubstF` on every standard formula `φ : Formula` (structural induction on `φ`.). -/
lemma mSubstF_code_unique (φ : Formula) (x : ℕ) (u : Term) {r : M}
    (h : mSubstF (mOfNat φ.code : M) (mOfNat x) (mOfNat u.code) r) :
    r = mOfNat (φ.subst x u).code := by
  have tag_ne : ∀ {i j : ℕ} {a b : M}, i ≠ j →
      mPair (mOfNat i : M) a = mPair (mOfNat j) b → False :=
    fun hne he => hne (mOfNat_injective (mPair_inj he).1)
  have unpack : ∀ {f' r' : M}, mSubstF f' (mOfNat x) (mOfNat u.code) r' →
      StepSubstF (mOfNat x) (mOfNat u.code) (mPair f' r')
        (fun p => mTrace (StepSubstF (mOfNat x) (mOfNat u.code)) p) := by
    intro f' r' hs
    obtain ⟨_, c, d, n, hn, hall⟩ := (mSubstF_iff _ _ _ _).mp hs
    obtain ⟨cur, hcur, hst⟩ := hall n ⟨0, by ring⟩
    rw [← m_beta_unique hn hcur] at hst
    exact stepSubstF_mono _ _ _ _ _ (fun p ⟨j, hj, hbj⟩ =>
      ⟨c, d, j, hbj, fun idx hi =>
        hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj; ⟨k + 1, by rw [ek]; ring⟩))⟩) hst
  have hnf_std : ∀ {ψ : Formula}, mNotFree (mOfNat ψ.code : M) (mOfNat x) → x ∉ ψ.freeVars := by
    have hnt_std : ∀ {t : Term}, mNotInT (mOfNat t.code : M) (mOfNat x) → x ∉ t.vars := by
      intro t; induction t with
      | var y =>
        intro ht; rw [← mVarC_ofNat] at ht
        obtain ⟨c, d, n, hn, hall⟩ := (mNotInT_iff _ _).mp ht
        obtain ⟨cur, hcur, hs⟩ := hall n ⟨0, by ring⟩; rw [← m_beta_unique hn hcur] at hs
        rcases hs with ⟨z, hne, e⟩ | e | ⟨_, _, e⟩ | ⟨_, _, _, _, e | e⟩
        · rcases mPair_inj e with ⟨_, rfl⟩
          simp only [Term.vars, Finset.mem_singleton]; exact fun hy => hne (congrArg mOfNat hy.symm)
        · exact (tag_ne (by omega) (e.trans mZeroC_eq)).elim
        · exact (tag_ne (by omega) e).elim
        · exact (tag_ne (by omega) e).elim
        · exact (tag_ne (by omega) e).elim
      | zero => intro _; simp [Term.vars]
      | succ t ih =>
        intro ht; rw [← mSuccC_ofNat] at ht
        obtain ⟨c, d, n, hn, hall⟩ := (mNotInT_iff _ _).mp ht
        obtain ⟨cur, hcur, hs⟩ := hall n ⟨0, by ring⟩; rw [← m_beta_unique hn hcur] at hs
        rcases hs with ⟨_, _, e⟩ | e | ⟨a, ⟨j, hj, hbj⟩, e⟩ | ⟨_, _, _, _, e | e⟩
        · exact (tag_ne (by omega) e).elim
        · exact (tag_ne (by omega) (e.trans mZeroC_eq)).elim
        · rcases mPair_inj e with ⟨_, rfl⟩
          exact ih ((mNotInT_iff _ _).mpr ⟨c, d, j, hbj, fun idx hi =>
            hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj; ⟨k + 1, by rw [ek]; ring⟩))⟩)
        · exact (tag_ne (by omega) e).elim
        · exact (tag_ne (by omega) e).elim
      | add a b i1 i2 =>
        intro ht; rw [← mAddC_ofNat] at ht
        obtain ⟨c, d, n, hn, hall⟩ := (mNotInT_iff _ _).mp ht
        obtain ⟨cur, hcur, hs⟩ := hall n ⟨0, by ring⟩; rw [← m_beta_unique hn hcur] at hs
        rcases hs with ⟨_, _, e⟩ | e | ⟨_, _, e⟩ |
            ⟨p, q, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, e | e⟩
        · exact (tag_ne (by omega) e).elim
        · exact (tag_ne (by omega) (e.trans mZeroC_eq)).elim
        · exact (tag_ne (by omega) e).elim
        · rcases mPair_inj (mPair_inj e).2 with ⟨rfl, rfl⟩
          exact Finset.notMem_union.mpr
            ⟨i1 ((mNotInT_iff _ _).mpr ⟨c, d, j₁, hb₁, fun idx hi =>
              hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj₁; ⟨k + 1, by rw [ek]; ring⟩))⟩),
             i2 ((mNotInT_iff _ _).mpr ⟨c, d, j₂, hb₂, fun idx hi =>
              hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj₂; ⟨k + 1, by rw [ek]; ring⟩))⟩)⟩
        · exact (tag_ne (by omega) e).elim
      | mul a b i1 i2 =>
        intro ht; rw [← mMulC_ofNat] at ht
        obtain ⟨c, d, n, hn, hall⟩ := (mNotInT_iff _ _).mp ht
        obtain ⟨cur, hcur, hs⟩ := hall n ⟨0, by ring⟩; rw [← m_beta_unique hn hcur] at hs
        rcases hs with ⟨_, _, e⟩ | e | ⟨_, _, e⟩ |
            ⟨p, q, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, e | e⟩
        · exact (tag_ne (by omega) e).elim
        · exact (tag_ne (by omega) (e.trans mZeroC_eq)).elim
        · exact (tag_ne (by omega) e).elim
        · exact (tag_ne (by omega) e).elim
        · rcases mPair_inj (mPair_inj e).2 with ⟨rfl, rfl⟩
          exact Finset.notMem_union.mpr
            ⟨i1 ((mNotInT_iff _ _).mpr ⟨c, d, j₁, hb₁, fun idx hi =>
              hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj₁; ⟨k + 1, by rw [ek]; ring⟩))⟩),
             i2 ((mNotInT_iff _ _).mpr ⟨c, d, j₂, hb₂, fun idx hi =>
              hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj₂; ⟨k + 1, by rw [ek]; ring⟩))⟩)⟩
    intro ψ; induction ψ with
    | bot => intro _; simp [Formula.freeVars]
    | eq a b =>
      intro hf; rw [← mEqC_ofNat] at hf
      obtain ⟨c, d, n, hn, hall⟩ := (mNotFree_iff _ _).mp hf
      obtain ⟨cur, hcur, hs⟩ := hall n ⟨0, by ring⟩; rw [← m_beta_unique hn hcur] at hs
      rcases hs with e | ⟨p, q, hp, hq, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩
      · exact (tag_ne (by omega) (e.trans mBotC_eq)).elim
      · rcases mPair_inj (mPair_inj e).2 with ⟨rfl, rfl⟩
        exact Finset.notMem_union.mpr ⟨hnt_std hp, hnt_std hq⟩
      · exact (tag_ne (by omega) e).elim
      · exact (tag_ne (by omega) e).elim
      · exact (tag_ne (by omega) e).elim
    | imp a b i1 i2 =>
      intro hf; rw [← mImpC_ofNat] at hf
      obtain ⟨c, d, n, hn, hall⟩ := (mNotFree_iff _ _).mp hf
      obtain ⟨cur, hcur, hs⟩ := hall n ⟨0, by ring⟩; rw [← m_beta_unique hn hcur] at hs
      rcases hs with e | ⟨_, _, _, _, e⟩ |
          ⟨p, q, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, e⟩ | ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩
      · exact (tag_ne (by omega) (e.trans mBotC_eq)).elim
      · exact (tag_ne (by omega) e).elim
      · rcases mPair_inj (mPair_inj e).2 with ⟨rfl, rfl⟩
        exact Finset.notMem_union.mpr
          ⟨i1 ((mNotFree_iff _ _).mpr ⟨c, d, j₁, hb₁, fun idx hi =>
            hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj₁; ⟨k + 1, by rw [ek]; ring⟩))⟩),
           i2 ((mNotFree_iff _ _).mpr ⟨c, d, j₂, hb₂, fun idx hi =>
            hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj₂; ⟨k + 1, by rw [ek]; ring⟩))⟩)⟩
      · exact (tag_ne (by omega) e).elim
      · exact (tag_ne (by omega) e).elim
    | all y a ih =>
      intro hf; rw [← mAllC_ofNat] at hf
      obtain ⟨c, d, n, hn, hall⟩ := (mNotFree_iff _ _).mp hf
      obtain ⟨cur, hcur, hs⟩ := hall n ⟨0, by ring⟩; rw [← m_beta_unique hn hcur] at hs
      rcases hs with e | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨p, _, e⟩ |
          ⟨z, p, hne, ⟨j, hj, hbj⟩, e⟩
      · exact (tag_ne (by omega) (e.trans mBotC_eq)).elim
      · exact (tag_ne (by omega) e).elim
      · exact (tag_ne (by omega) e).elim
      · rcases mPair_inj (mPair_inj e).2 with ⟨e1, _⟩
        have : y = x := mOfNat_injective e1; simp [Formula.freeVars, this]
      · rcases mPair_inj (mPair_inj e).2 with ⟨rfl, rfl⟩
        have : x ∉ a.freeVars := ih ((mNotFree_iff _ _).mpr ⟨c, d, j, hbj, fun idx hi =>
          hall idx (mLt_of_lt_of_le hi (let ⟨k, ek⟩ := hj; ⟨k + 1, by rw [ek]; ring⟩))⟩)
        simp [Formula.freeVars, this]
  have hu := mIsTerm_code (M := M) u
  induction φ generalizing r with
  | bot =>
    rcases unpack h with e | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
        ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩
    · exact (mPair_inj e).2
    all_goals exact (tag_ne (by omega) (mBotC_eq.symm.trans (mPair_inj e).1)).elim
  | eq a b =>
    rw [← mEqC_ofNat] at h
    rcases unpack h with e | ⟨p, rp, q, rq, hp, hq, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
        ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩
    · exact (tag_ne (by omega) ((mPair_inj e).1.trans mBotC_eq)).elim
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj (mPair_inj e1).2 with ⟨rfl, rfl⟩
      rw [mSubstT_code_unique a x u hp, mSubstT_code_unique b x u hq, mEqC_ofNat]; rfl
    all_goals exact (tag_ne (by omega) (mPair_inj e).1).elim
  | imp a b i1 i2 =>
    rw [← mImpC_ofNat] at h
    rcases unpack h with e | ⟨_, _, _, _, _, _, e⟩ | ⟨p, rp, q, rq, hp, hq, e⟩ |
        ⟨_, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩
    · exact (tag_ne (by omega) ((mPair_inj e).1.trans mBotC_eq)).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj (mPair_inj e1).2 with ⟨rfl, rfl⟩
      rw [i1 ((mSubstF_iff _ _ _ _).mpr ⟨hu, hp⟩),
          i2 ((mSubstF_iff _ _ _ _).mpr ⟨hu, hq⟩), mImpC_ofNat]; rfl
    all_goals exact (tag_ne (by omega) (mPair_inj e).1).elim
  | all y a ih =>
    rw [← mAllC_ofNat] at h
    rcases unpack h with e | ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, e⟩ |
        ⟨p, _, e⟩ | ⟨z, p, hne, hnf, e⟩ | ⟨z, p, rp, hne, _, hp, e⟩
    · exact (tag_ne (by omega) ((mPair_inj e).1.trans mBotC_eq)).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · exact (tag_ne (by omega) (mPair_inj e).1).elim
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj (mPair_inj e1).2 with ⟨e2, rfl⟩
      have hyx : y = x := mOfNat_injective e2
      subst hyx; simp [Formula.subst, mAllC_ofNat]
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj (mPair_inj e1).2 with ⟨rfl, rfl⟩
      have hyx : y ≠ x := fun hy => hne (congrArg mOfNat hy)
      simp [Formula.subst, hyx, subst_not_free (hnf_std hnf), mAllC_ofNat]
    · rcases mPair_inj e with ⟨e1, rfl⟩
      rcases mPair_inj (mPair_inj e1).2 with ⟨rfl, rfl⟩
      have hyx : y ≠ x := fun hy => hne (congrArg mOfNat hy)
      rw [ih ((mSubstF_iff _ _ _ _).mpr ⟨hu, hp⟩), mAllC_ofNat]
      simp [Formula.subst, hyx]

lemma sSubst0Num_spec (α : Formula) (r : M) :
    sSubst0Num.eval (fun i => if i.1 = 0 then mOfNat α.code else r) ↔
      r = mOfNat (α.subst 0 (numeral α.code)).code := by
  simp only [sSubst0Num, S1.eval, eval_sApp2_isNum, eval_sApp4_substF, TExpr.eval, tv]
  have h0 : ∀ u : M, Fin.snoc (α := fun _ => M) (fun i : Fin 2 => if i.1 = 0 then (mOfNat α.code : M) else r) u ⟨0, by omega⟩ = mOfNat α.code :=
    fun u => by simp [Fin.snoc]
  have h1 : ∀ u : M, Fin.snoc (α := fun _ => M) (fun i : Fin 2 => if i.1 = 0 then (mOfNat α.code : M) else r) u ⟨1, by omega⟩ = r :=
    fun u => by simp [Fin.snoc]
  have h2 : ∀ u : M, Fin.snoc (α := fun _ => M) (fun i : Fin 2 => if i.1 = 0 then (mOfNat α.code : M) else r) u ⟨2, by omega⟩ = u :=
    fun u => snoc_eq_last _ u _
  simp only [h0, h1, h2, mIsNum_eq_mNum, mNum_ofNat, exists_eq_left]
  refine ⟨fun h => mSubstF_code_unique α 0 (numeral α.code) h, fun hr => ?_⟩
  rw [hr]; simpa only [mOfNat_zero] using mSubstF_code (M := M) (substitutable_of_closed α 0 (numeral_vars α.code))

/-! #### Closure of `mProv` in any `PAModel M` (yields D1, D2, and formalized `PA` helpers) -/

lemma stepProv_mono : ∀ z (P Q : M → Prop), (∀ y, P y → Q y) → StepProv z P → StepProv z Q := by
  rintro z P Q h (h1 | ⟨a, ha, hi⟩ | ⟨x, a, ha, e⟩)
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨a, h a ha, h _ hi⟩)
  · exact Or.inr (Or.inr ⟨x, a, h a ha, e⟩)

lemma m_prov_ax {g : M} (h : mAxiom g) : mProv g :=
  (mProv_iff g).mpr (mTrace_base stepProv_mono (Or.inl h))

lemma m_prov_mp {a b : M} (hab : mProv (mImpC a b)) (ha : mProv a) : mProv b :=
  (mProv_iff b).mpr (mTrace_step2 stepProv_mono ((mProv_iff a).mp ha) ((mProv_iff _).mp hab)
    fun _ pa pab => Or.inr (Or.inl ⟨a, pa, pab⟩))

lemma m_prov_gen (x : M) {a : M} (ha : mProv a) : mProv (mAllC x a) :=
  (mProv_iff _).mpr (mTrace_step1 stepProv_mono ((mProv_iff a).mp ha)
    fun _ pa => Or.inr (Or.inr ⟨x, a, pa, rfl⟩))

lemma m_prov_propK {a b : M} (ha : mIsForm a) (hb : mIsForm b) : mProv (mImpC a (mImpC b a)) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inl ⟨a, b, ha, hb, rfl⟩))

lemma m_prov_propS {a b c : M} (ha : mIsForm a) (hb : mIsForm b) (hc : mIsForm c) :
    mProv (mImpC (mImpC a (mImpC b c)) (mImpC (mImpC a b) (mImpC a c))) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inl ⟨a, b, c, ha, hb, hc, rfl⟩)))

lemma m_prov_dne {a : M} (ha : mIsForm a) : mProv (mImpC (mNegC (mNegC a)) a) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))))

lemma m_prov_allElim {x a t r : M} (hs : mSubstF a x t r) : mProv (mImpC (mAllC x a) r) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, a, t, r, hs, rfl⟩)))))

lemma m_prov_allImp (x : M) {a b : M} (ha : mIsForm a) (hb : mIsForm b) :
    mProv (mImpC (mAllC x (mImpC a b)) (mImpC (mAllC x a) (mAllC x b))) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, a, b, ha, hb, rfl⟩))))))

lemma m_prov_allIntro {x a : M} (hnf : mNotFree a x) : mProv (mImpC a (mAllC x a)) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, a, hnf, rfl⟩)))))))

lemma m_prov_eqRefl {t : M} (ht : mIsTerm t) : mProv (mEqC t t) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, rfl⟩))))))))

lemma m_prov_eqSubst {x a t₁ t₂ r₁ r₂ : M} (s1 : mSubstF a x t₁ r₁) (s2 : mSubstF a x t₂ r₂) :
    mProv (mImpC (mEqC t₁ t₂) (mImpC r₁ r₂)) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨x, a, t₁, t₂, r₁, r₂, s1, s2, rfl⟩)))))))))

lemma m_prov_ind {x a a0 as : M} (s0 : mSubstF a x mZeroC a0)
    (ss : mSubstF a x (mSuccC (mVarC x)) as) :
    mProv (mImpC a0 (mImpC (mAllC x (mImpC a as)) (mAllC x a))) :=
  m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, a, a0, as, s0, ss, rfl⟩)))))))))))))))

/-- Every standard `PA` theorem is provable in the formalized `mProv` of every `PAModel M` (D1). -/
lemma m_prov_of_pa {φ : Formula} (h : PAProves φ) : mProv (mOfNat φ.code : M) := by
  induction h with
  | propK a b =>
    simpa only [mImpC_ofNat] using m_prov_propK (M := M) (mIsForm_code a) (mIsForm_code b)
  | propS a b c =>
    simpa only [mImpC_ofNat] using
      m_prov_propS (M := M) (mIsForm_code a) (mIsForm_code b) (mIsForm_code c)
  | dne a => simpa only [mImpC_ofNat, mNegC_ofNat] using m_prov_dne (M := M) (mIsForm_code a)
  | allElim x a t hs =>
    simpa only [mImpC_ofNat, mAllC_ofNat] using m_prov_allElim (M := M) (mSubstF_code hs)
  | allImp x a b =>
    simpa only [mImpC_ofNat, mAllC_ofNat] using
      m_prov_allImp (M := M) (mOfNat x) (mIsForm_code a) (mIsForm_code b)
  | allIntro x a hnf =>
    simpa only [mImpC_ofNat, mAllC_ofNat] using m_prov_allIntro (M := M) (mNotFree_code hnf)
  | eqRefl t => simpa only [mEqC_ofNat] using m_prov_eqRefl (M := M) (mIsTerm_code t)
  | eqSubst x a t₁ t₂ s1 s2 =>
    simpa only [mImpC_ofNat, mEqC_ofNat] using
      m_prov_eqSubst (M := M) (mSubstF_code s1) (mSubstF_code s2)
  | succNeZero =>
    exact m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl rfl))))))))))
  | succInj =>
    exact m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | addZero =>
    exact m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  | addSucc =>
    exact m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  | mulZero =>
    exact m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  | mulSucc =>
    exact m_prov_ax ((mAxiom_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
  | induction x a =>
    have s0 : mSubstF (mOfNat a.code : M) (mOfNat x) mZeroC (mOfNat (a.subst x .zero).code) :=
      mSubstF_code (substitutable_of_closed a x (u := .zero) rfl)
    have ss : mSubstF (mOfNat a.code : M) (mOfNat x) (mSuccC (mVarC (mOfNat x)))
        (mOfNat (a.subst x (.succ (.var x))).code) := by
      rw [mVarC_ofNat, mSuccC_ofNat]; exact mSubstF_code (substitutable_succ_self a x)
    simpa only [mImpC_ofNat, mAllC_ofNat] using m_prov_ind s0 ss
  | mp h1 h2 i1 i2 => rw [← mImpC_ofNat] at i1; exact m_prov_mp i1 i2
  | gen x _ ih => rw [← mAllC_ofNat]; exact m_prov_gen (mOfNat x) ih

/-! #### Formalized propositional, quantifier, and numeral deduction inside `mProv` -/

lemma m_prov_id {a : M} (ha : mIsForm a) : mProv (mImpC a a) :=
  m_prov_mp (m_prov_mp (m_prov_propS ha (mIsForm_imp ha ha) ha)
    (m_prov_propK ha (mIsForm_imp ha ha))) (m_prov_propK ha ha)

lemma m_prov_wk {a b : M} (ha : mIsForm a) (hb : mIsForm b) (h : mProv b) : mProv (mImpC a b) :=
  m_prov_mp (m_prov_propK hb ha) h

lemma m_prov_syl {a b c : M} (ha : mIsForm a) (hb : mIsForm b) (hc : mIsForm c)
    (h1 : mProv (mImpC a b)) (h2 : mProv (mImpC b c)) : mProv (mImpC a c) :=
  m_prov_mp (m_prov_mp (m_prov_propS ha hb hc) (m_prov_wk ha (mIsForm_imp hb hc) h2)) h1

lemma m_prov_mp2 {a b c : M} (ha : mIsForm a) (hb : mIsForm b) (hc : mIsForm c)
    (h1 : mProv (mImpC a (mImpC b c))) (h2 : mProv (mImpC a b)) : mProv (mImpC a c) :=
  m_prov_mp (m_prov_mp (m_prov_propS ha hb hc) h1) h2

lemma m_prov_swap {a b c : M} (ha : mIsForm a) (hb : mIsForm b) (hc : mIsForm c)
    (h : mProv (mImpC a (mImpC b c))) : mProv (mImpC b (mImpC a c)) :=
  m_prov_syl hb (mIsForm_imp ha hb) (mIsForm_imp ha hc) (m_prov_propK hb ha)
    (m_prov_mp (m_prov_propS ha hb hc) h)

lemma m_prov_exfalso {a : M} (ha : mIsForm a) : mProv (mImpC mBotC a) :=
  m_prov_syl mIsForm_bot (mIsForm_neg (mIsForm_neg ha)) ha
    (m_prov_propK mIsForm_bot (mIsForm_neg ha)) (m_prov_dne ha)

lemma m_prov_andI {a b : M} (ha : mIsForm a) (hb : mIsForm b) (pa : mProv a) (pb : mProv b) :
    mProv (mAndC a b) := by
  have hf : mIsForm (mImpC a (mNegC b)) := mIsForm_imp ha (mIsForm_neg hb)
  have h1 := m_prov_mp2 hf ha (mIsForm_neg hb) (m_prov_id hf) (m_prov_wk hf ha pa)
  exact m_prov_mp2 hf hb mIsForm_bot h1 (m_prov_wk hf hb pb)

lemma m_prov_orI1 {a b : M} (ha : mIsForm a) (hb : mIsForm b) (pa : mProv a) :
    mProv (mOrC a b) := by
  have hna := mIsForm_neg ha
  exact m_prov_syl hna mIsForm_bot hb
    (m_prov_mp2 hna ha mIsForm_bot (m_prov_id hna) (m_prov_wk hna ha pa)) (m_prov_exfalso hb)

lemma m_prov_orI2 {a b : M} (ha : mIsForm a) (hb : mIsForm b) (pb : mProv b) :
    mProv (mOrC a b) := m_prov_wk (mIsForm_neg ha) hb pb

lemma m_prov_exI {x a t r : M} (ha : mIsForm a) (hs : mSubstF a x t r) (hr : mIsForm r)
    (pr : mProv r) : mProv (mExC x a) := by
  have hf : mIsForm (mAllC x (mNegC a)) := mIsForm_all x (mIsForm_neg ha)
  exact m_prov_mp2 hf hr mIsForm_bot (m_prov_allElim (mSubstF_neg hs)) (m_prov_wk hf hr pr)

lemma m_prov_exElim {w a b : M} (ha : mIsForm a) (hb : mIsForm b) (hnf : mNotFree b w)
    (h : mProv (mAllC w (mImpC a b))) : mProv (mImpC (mExC w a) b) := by
  have hna := mIsForm_neg ha; have hnb := mIsForm_neg hb
  have hab := mIsForm_imp ha hb; have hanb := mIsForm_imp ha hnb
  have hcp : mProv (mImpC (mImpC a b) (mImpC (mNegC b) (mNegC a))) := by
    have t1 : mProv (mImpC (mImpC a b) (mImpC (mImpC a (mNegC b)) (mNegC a))) :=
      m_prov_swap hanb hab hna (m_prov_propS ha hb mIsForm_bot)
    have s2 : mProv (mImpC (mImpC (mImpC a (mNegC b)) (mNegC a))
        (mImpC (mImpC (mNegC b) (mImpC a (mNegC b))) (mImpC (mNegC b) (mNegC a)))) :=
      m_prov_syl (mIsForm_imp hanb hna) (mIsForm_imp hnb (mIsForm_imp hanb hna))
        (mIsForm_imp (mIsForm_imp hnb hanb) (mIsForm_imp hnb hna))
        (m_prov_propK (mIsForm_imp hanb hna) hnb) (m_prov_propS hnb hanb hna)
    have t2 : mProv (mImpC (mImpC (mImpC a (mNegC b)) (mNegC a)) (mImpC (mNegC b) (mNegC a))) :=
      m_prov_mp (m_prov_swap (mIsForm_imp hanb hna) (mIsForm_imp hnb hanb) (mIsForm_imp hnb hna) s2)
        (m_prov_propK hnb ha)
    exact m_prov_syl hab (mIsForm_imp hanb hna) (mIsForm_imp hnb hna) t1 t2
  have h2 : mProv (mAllC w (mImpC (mNegC b) (mNegC a))) :=
    m_prov_mp (m_prov_mp (m_prov_allImp w hab (mIsForm_imp hnb hna)) (m_prov_gen w hcp)) h
  have h3 : mProv (mImpC (mNegC b) (mAllC w (mNegC a))) :=
    m_prov_syl hnb (mIsForm_all w hnb) (mIsForm_all w hna)
      (m_prov_allIntro (mNotFree_neg hnf)) (m_prov_mp (m_prov_allImp w hnb hna) h2)
  have hfa : mIsForm (mAllC w (mNegC a)) := mIsForm_all w hna
  have h4 : mProv (mImpC (mNegC (mAllC w (mNegC a))) (mNegC (mNegC b))) :=
    m_prov_swap hnb (mIsForm_neg hfa) mIsForm_bot
      (m_prov_syl hnb hfa (mIsForm_neg (mIsForm_neg hfa)) h3
        (m_prov_swap (mIsForm_neg hfa) hfa mIsForm_bot (m_prov_id (mIsForm_neg hfa))))
  exact m_prov_syl (mIsForm_neg hfa) (mIsForm_neg hnb) hb h4 (m_prov_dne hb)

/-! #### Formalized equality & arithmetic on `mNum` inside `mProv` -/

lemma mNotInT_of_lt {t y : M} (ht : mIsTerm t) (hlt : mLt t y) : mNotInT t y := by
  have hpr : ∀ p q : M, mLe q (mPair p q) := fun p q => by
    classical dsimp only [mPair]; split_ifs with hp
    · rcases m_zero_or_succ q with rfl | ⟨q', rfl⟩
      · exact (mNot_lt_zero p hp).elim
      · exact ⟨q' * (q' + 1) + p, by ring⟩
    · exact ⟨p * p + p, by ring⟩
  have hpl : ∀ p q : M, mLe p (mPair p q) := fun p q => by
    classical dsimp only [mPair]; split_ifs with hp
    · rcases hp with ⟨k, rfl⟩; exact ⟨(p + (k + 1)) * (p + (k + 1)), by ring⟩
    · exact ⟨p * p + q, by ring⟩
  obtain ⟨c, d, n, hnt, hall⟩ := (mIsTerm_iff t).mp ht
  have hdef : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
      ∀ cur, mBetaRel c d (v 0) cur → mLt cur y → mNotInT cur y) := by
    have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
      (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_imp (defN_lt (.var ⟨1, by omega⟩) (.const y))
        (defN_mNotInT (.var ⟨1, by omega⟩) (.const y))))
    exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
  exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mLt cur y → mNotInT cur y) hdef (fun k ih hk cur hcur hcy => by
    obtain ⟨cur', hcur', hs⟩ := hall k hk; rw [m_beta_unique hcur hcur'] at hcy ⊢
    rcases hs with ⟨z, rfl⟩ | rfl | ⟨p, ⟨j, hj, hbj⟩, rfl⟩ |
        ⟨p, q, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl | rfl⟩
    · exact mNotInT_var (fun e => by subst e; exact mLt_irrefl z (mLt_of_le_of_lt (hpr (mOfNat 0) z) hcy))
    · exact mNotInT_zero y
    · exact mNotInT_succ (ih j hj (mLt_trans hj hk) p hbj (mLt_of_le_of_lt (hpr _ p) hcy))
    · have hpq := mLt_of_le_of_lt (hpr _ (mPair p q)) hcy
      exact mNotInT_add (ih j₁ hj₁ (mLt_trans hj₁ hk) p hb₁ (mLt_of_le_of_lt (hpl p q) hpq))
        (ih j₂ hj₂ (mLt_trans hj₂ hk) q hb₂ (mLt_of_le_of_lt (hpr p q) hpq))
    · have hpq := mLt_of_le_of_lt (hpr _ (mPair p q)) hcy
      exact mNotInT_mul (ih j₁ hj₁ (mLt_trans hj₁ hk) p hb₁ (mLt_of_le_of_lt (hpl p q) hpq))
        (ih j₂ hj₂ (mLt_trans hj₂ hk) q hb₂ (mLt_of_le_of_lt (hpr p q) hpq)))
    n ⟨0, by ring⟩ t hnt hlt

lemma m_prov_eq_symm {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) (h : mProv (mEqC a b)) :
    mProv (mEqC b a) := by
  let x : M := a + 1
  have hax : mNotInT a x := mNotInT_of_lt ha ⟨0, by dsimp [x]; ring⟩
  exact m_prov_mp (m_prov_mp (m_prov_eqSubst
    (mSubstF_eq (mSubstT_var_self x ha) (mSubstT_of_notInT hax ha))
    (mSubstF_eq (mSubstT_var_self x hb) (mSubstT_of_notInT hax hb))) h) (m_prov_eqRefl ha)

lemma m_prov_eq_trans_imp {a b c : M} (ha : mIsTerm a) (hb : mIsTerm b) (hc : mIsTerm c) :
    mProv (mImpC (mEqC b c) (mImpC (mEqC a b) (mEqC a c))) := by
  let x : M := a + 1
  have hax : mNotInT a x := mNotInT_of_lt ha ⟨0, by dsimp [x]; ring⟩
  exact m_prov_eqSubst (mSubstF_eq (mSubstT_of_notInT hax hb) (mSubstT_var_self x hb))
    (mSubstF_eq (mSubstT_of_notInT hax hc) (mSubstT_var_self x hc))

lemma m_prov_eq_trans {a b c : M} (ha : mIsTerm a) (hb : mIsTerm b) (hc : mIsTerm c)
    (h1 : mProv (mEqC a b)) (h2 : mProv (mEqC b c)) : mProv (mEqC a c) :=
  m_prov_mp (m_prov_mp (m_prov_eq_trans_imp ha hb hc) h2) h1

lemma m_prov_cong_succ {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) (h : mProv (mEqC a b)) :
    mProv (mEqC (mSuccC a) (mSuccC b)) := by
  let x : M := a + 1
  have hax : mNotInT a x := mNotInT_of_lt ha ⟨0, by dsimp [x]; ring⟩
  exact m_prov_mp (m_prov_mp (m_prov_eqSubst
    (mSubstF_eq (mSubstT_succ (mSubstT_of_notInT hax ha)) (mSubstT_succ (mSubstT_var_self x ha)))
    (mSubstF_eq (mSubstT_succ (mSubstT_of_notInT hax hb)) (mSubstT_succ (mSubstT_var_self x hb))))
    h) (m_prov_eqRefl (mIsTerm_succ ha))

lemma m_prov_cong_add {a₁ a₂ b₁ b₂ : M} (ha₁ : mIsTerm a₁) (ha₂ : mIsTerm a₂)
    (hb₁ : mIsTerm b₁) (hb₂ : mIsTerm b₂)
    (ha : mProv (mEqC a₁ a₂)) (hb : mProv (mEqC b₁ b₂)) :
    mProv (mEqC (mAddC a₁ b₁) (mAddC a₂ b₂)) := by
  let x : M := a₁ + b₁ + a₂ + 1
  have h1 : mProv (mEqC (mAddC a₁ b₁) (mAddC a₂ b₁)) :=
    m_prov_mp (m_prov_mp (m_prov_eqSubst
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_add (mNotInT_of_lt ha₁ ⟨b₁ + a₂, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) ha₁)
        (mSubstT_add (mSubstT_var_self x ha₁)
          (mSubstT_of_notInT (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩) ha₁)))
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_add (mNotInT_of_lt ha₁ ⟨b₁ + a₂, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) ha₂)
        (mSubstT_add (mSubstT_var_self x ha₂)
          (mSubstT_of_notInT (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩) ha₂)))) ha)
      (m_prov_eqRefl (mIsTerm_add ha₁ hb₁))
  have h2 : mProv (mEqC (mAddC a₂ b₁) (mAddC a₂ b₂)) :=
    m_prov_mp (m_prov_mp (m_prov_eqSubst
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_add (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) hb₁)
        (mSubstT_add (mSubstT_of_notInT (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩) hb₁)
          (mSubstT_var_self x hb₁)))
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_add (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) hb₂)
        (mSubstT_add (mSubstT_of_notInT (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩) hb₂)
          (mSubstT_var_self x hb₂)))) hb)
      (m_prov_eqRefl (mIsTerm_add ha₂ hb₁))
  exact m_prov_eq_trans (mIsTerm_add ha₁ hb₁) (mIsTerm_add ha₂ hb₁) (mIsTerm_add ha₂ hb₂) h1 h2

lemma m_prov_cong_mul {a₁ a₂ b₁ b₂ : M} (ha₁ : mIsTerm a₁) (ha₂ : mIsTerm a₂)
    (hb₁ : mIsTerm b₁) (hb₂ : mIsTerm b₂)
    (ha : mProv (mEqC a₁ a₂)) (hb : mProv (mEqC b₁ b₂)) :
    mProv (mEqC (mMulC a₁ b₁) (mMulC a₂ b₂)) := by
  let x : M := a₁ + b₁ + a₂ + 1
  have h1 : mProv (mEqC (mMulC a₁ b₁) (mMulC a₂ b₁)) :=
    m_prov_mp (m_prov_mp (m_prov_eqSubst
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_mul (mNotInT_of_lt ha₁ ⟨b₁ + a₂, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) ha₁)
        (mSubstT_mul (mSubstT_var_self x ha₁)
          (mSubstT_of_notInT (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩) ha₁)))
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_mul (mNotInT_of_lt ha₁ ⟨b₁ + a₂, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) ha₂)
        (mSubstT_mul (mSubstT_var_self x ha₂)
          (mSubstT_of_notInT (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩) ha₂)))) ha)
      (m_prov_eqRefl (mIsTerm_mul ha₁ hb₁))
  have h2 : mProv (mEqC (mMulC a₂ b₁) (mMulC a₂ b₂)) :=
    m_prov_mp (m_prov_mp (m_prov_eqSubst
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_mul (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) hb₁)
        (mSubstT_mul (mSubstT_of_notInT (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩) hb₁)
          (mSubstT_var_self x hb₁)))
      (mSubstF_eq (mSubstT_of_notInT (mNotInT_mul (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩)
        (mNotInT_of_lt hb₁ ⟨a₁ + a₂, by ring⟩)) hb₂)
        (mSubstT_mul (mSubstT_of_notInT (mNotInT_of_lt ha₂ ⟨a₁ + b₁, by ring⟩) hb₂)
          (mSubstT_var_self x hb₂)))) hb)
      (m_prov_eqRefl (mIsTerm_mul ha₂ hb₁))
  exact m_prov_eq_trans (mIsTerm_mul ha₁ hb₁) (mIsTerm_mul ha₂ hb₁) (mIsTerm_mul ha₂ hb₂) h1 h2

/-- Instantiating the 6 arithmetic axioms inside `mProv` at arbitrary terms `a, b` (avoiding
variable capture with `1` by passing through a fresh intermediate variable `c = a + b + 2`). -/
lemma m_prov_ax_addZero {a : M} (ha : mIsTerm a) : mProv (mEqC (mAddC a mZeroC) a) := by
  have h0 : mProv (mAllC (0 : M) (mEqC (mAddC (mVarC 0) mZeroC) (mVarC 0))) := by
    have hp := m_prov_of_pa (M := M) .addZero
    rw [← mAllC_ofNat, ← mEqC_ofNat, ← mAddC_ofNat, ← mVarC_ofNat, mOfNat_zero] at hp
    exact hp
  exact m_prov_mp (m_prov_allElim (mSubstF_eq
    (mSubstT_add (mSubstT_var_self 0 ha) (mSubstT_zero 0 ha)) (mSubstT_var_self 0 ha))) h0

lemma m_prov_ax_mulZero {a : M} (ha : mIsTerm a) : mProv (mEqC (mMulC a mZeroC) mZeroC) := by
  have h0 : mProv (mAllC (0 : M) (mEqC (mMulC (mVarC 0) mZeroC) mZeroC)) := by
    have hp := m_prov_of_pa (M := M) .mulZero
    rw [← mAllC_ofNat, ← mEqC_ofNat, ← mMulC_ofNat, ← mVarC_ofNat, mOfNat_zero] at hp
    exact hp
  exact m_prov_mp (m_prov_allElim (mSubstF_eq
    (mSubstT_mul (mSubstT_var_self 0 ha) (mSubstT_zero 0 ha)) (mSubstT_zero 0 ha))) h0

lemma m_prov_ax_succNeZero {a : M} (ha : mIsTerm a) : mProv (mNegC (mEqC (mSuccC a) mZeroC)) := by
  have h0 : mProv (mAllC (0 : M) (mNegC (mEqC (mSuccC (mVarC 0)) mZeroC))) := by
    have hp := m_prov_of_pa (M := M) .succNeZero; dsimp only [mZeroC]; simpa only [axSuccNeZero, ← mAllC_ofNat, ← mNegC_ofNat, ← mEqC_ofNat, ← mSuccC_ofNat,
      ← mVarC_ofNat, mOfNat_zero] using hp
  exact m_prov_mp (m_prov_allElim (mSubstF_neg (mSubstF_eq
    (mSubstT_succ (mSubstT_var_self 0 ha)) (mSubstT_zero 0 ha)))) h0

lemma m_prov_ax_addSucc {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) :
    mProv (mEqC (mAddC a (mSuccC b)) (mSuccC (mAddC a b))) := by
  have hz0 : (mOfNat 1 : M) ≠ 0 := by rw [mOfNat_one]; simpa only [zero_add] using PAModel.succ_ne_zero (0 : M)
  have h0 : mProv (mAllC (0 : M) (mAllC (mOfNat 1) (mEqC (mAddC (mVarC 0) (mSuccC (mVarC (mOfNat 1))))
      (mSuccC (mAddC (mVarC 0) (mVarC (mOfNat 1))))))) := by
    have hp := m_prov_of_pa (M := M) .addSucc; simpa only [axAddSucc, ← mAllC_ofNat, ← mEqC_ofNat, ← mAddC_ofNat, ← mSuccC_ofNat,
      ← mVarC_ofNat, mOfNat_zero] using hp
  let z : M := a + b + 1 + 1
  have hz1 : z ≠ mOfNat 1 := fun e => by
    rw [mOfNat_one] at e
    exact PAModel.succ_ne_zero (a + b) (PAModel.succ_inj (show (a + b) + 1 + 1 = 0 + 1 by dsimp [z] at e; rw [e]; ring))
  have hbz : mNotInT b z := mNotInT_of_lt hb ⟨a + 1, by ring⟩
  have h1 := m_prov_mp (m_prov_allElim (mSubstF_all_ne hz0 (mNotInT_var hz1)
    (mSubstF_eq (mSubstT_add (mSubstT_var_self 0 (mIsTerm_var z))
        (mSubstT_succ (mSubstT_var_ne hz0 (mIsTerm_var z))))
      (mSubstT_succ (mSubstT_add (mSubstT_var_self 0 (mIsTerm_var z))
        (mSubstT_var_ne hz0 (mIsTerm_var z))))))) h0
  have h2 := m_prov_gen z (m_prov_mp (m_prov_allElim (mSubstF_eq
    (mSubstT_add (mSubstT_var_ne hz1 hb) (mSubstT_succ (mSubstT_var_self _ hb)))
    (mSubstT_succ (mSubstT_add (mSubstT_var_ne hz1 hb) (mSubstT_var_self _ hb))))) h1)
  exact m_prov_mp (m_prov_allElim (mSubstF_eq
    (mSubstT_add (mSubstT_var_self z ha) (mSubstT_succ (mSubstT_of_notInT hbz ha)))
    (mSubstT_succ (mSubstT_add (mSubstT_var_self z ha) (mSubstT_of_notInT hbz ha))))) h2

lemma m_prov_ax_mulSucc {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) :
    mProv (mEqC (mMulC a (mSuccC b)) (mAddC (mMulC a b) a)) := by
  let z : M := a + b + 1 + 1
  have hz0 : (mOfNat 1 : M) ≠ 0 := by rw [mOfNat_one]; simpa only [zero_add] using PAModel.succ_ne_zero (0 : M)
  have hz1 : z ≠ mOfNat 1 := fun e => by
    rw [mOfNat_one] at e
    exact PAModel.succ_ne_zero (a + b) (PAModel.succ_inj (show (a + b) + 1 + 1 = 0 + 1 by dsimp [z] at e; rw [e]; ring))
  have hbz : mNotInT b z := mNotInT_of_lt hb ⟨a + 1, by ring⟩
  have h0 : mProv (mAllC (0 : M) (mAllC (mOfNat 1) (mEqC (mMulC (mVarC 0) (mSuccC (mVarC (mOfNat 1))))
      (mAddC (mMulC (mVarC 0) (mVarC (mOfNat 1))) (mVarC 0))))) := by
    have hp := m_prov_of_pa (M := M) .mulSucc; simpa only [axMulSucc, ← mAllC_ofNat, ← mEqC_ofNat, ← mMulC_ofNat, ← mAddC_ofNat,
      ← mSuccC_ofNat, ← mVarC_ofNat, mOfNat_zero] using hp
  have h1 := m_prov_mp (m_prov_allElim (mSubstF_all_ne hz0 (mNotInT_var hz1)
    (mSubstF_eq (mSubstT_mul (mSubstT_var_self 0 (mIsTerm_var z))
        (mSubstT_succ (mSubstT_var_ne hz0 (mIsTerm_var z))))
      (mSubstT_add (mSubstT_mul (mSubstT_var_self 0 (mIsTerm_var z))
        (mSubstT_var_ne hz0 (mIsTerm_var z))) (mSubstT_var_self 0 (mIsTerm_var z)))))) h0
  have h2 := m_prov_gen z (m_prov_mp (m_prov_allElim (mSubstF_eq
    (mSubstT_mul (mSubstT_var_ne hz1 hb) (mSubstT_succ (mSubstT_var_self _ hb)))
    (mSubstT_add (mSubstT_mul (mSubstT_var_ne hz1 hb) (mSubstT_var_self _ hb))
      (mSubstT_var_ne hz1 hb)))) h1)
  exact m_prov_mp (m_prov_allElim (mSubstF_eq
    (mSubstT_mul (mSubstT_var_self z ha) (mSubstT_succ (mSubstT_of_notInT hbz ha)))
    (mSubstT_add (mSubstT_mul (mSubstT_var_self z ha) (mSubstT_of_notInT hbz ha))
      (mSubstT_var_self z ha)))) h2

lemma m_prov_ax_succInj {a b : M} (ha : mIsTerm a) (hb : mIsTerm b) :
    mProv (mImpC (mEqC (mSuccC a) (mSuccC b)) (mEqC a b)) := by
  let z : M := a + b + 1 + 1
  have hz0 : (mOfNat 1 : M) ≠ 0 := by rw [mOfNat_one]; simpa only [zero_add] using PAModel.succ_ne_zero (0 : M)
  have hz1 : z ≠ mOfNat 1 := fun e => by
    rw [mOfNat_one] at e
    exact PAModel.succ_ne_zero (a + b) (PAModel.succ_inj (show (a + b) + 1 + 1 = 0 + 1 by dsimp [z] at e; rw [e]; ring))
  have hbz : mNotInT b z := mNotInT_of_lt hb ⟨a + 1, by ring⟩
  have h0 : mProv (mAllC (0 : M) (mAllC (mOfNat 1) (mImpC
      (mEqC (mSuccC (mVarC 0)) (mSuccC (mVarC (mOfNat 1))))
      (mEqC (mVarC 0) (mVarC (mOfNat 1)))))) := by
    have hp := m_prov_of_pa (M := M) .succInj; simpa only [axSuccInj, ← mAllC_ofNat, ← mImpC_ofNat, ← mEqC_ofNat, ← mSuccC_ofNat,
      ← mVarC_ofNat, mOfNat_zero] using hp
  have vz := mIsTerm_var z
  have h1 := m_prov_mp (m_prov_allElim (mSubstF_all_ne hz0 (mNotInT_var hz1)
    (mSubstF_imp (mSubstF_eq (mSubstT_succ (mSubstT_var_self 0 vz))
        (mSubstT_succ (mSubstT_var_ne hz0 vz)))
      (mSubstF_eq (mSubstT_var_self 0 vz) (mSubstT_var_ne hz0 vz))))) h0
  have h2 := m_prov_gen z (m_prov_mp (m_prov_allElim (mSubstF_imp
    (mSubstF_eq (mSubstT_succ (mSubstT_var_ne hz1 hb)) (mSubstT_succ (mSubstT_var_self _ hb)))
    (mSubstF_eq (mSubstT_var_ne hz1 hb) (mSubstT_var_self _ hb)))) h1)
  exact m_prov_mp (m_prov_allElim (mSubstF_imp
    (mSubstF_eq (mSubstT_succ (mSubstT_var_self z ha)) (mSubstT_succ (mSubstT_of_notInT hbz ha)))
    (mSubstF_eq (mSubstT_var_self z ha) (mSubstT_of_notInT hbz ha)))) h2

lemma defN_withPair {k : ℕ} (tag : M) (a b : PExpr M k)
    (P : (Fin (k + 1) → M) → Prop) (hP : DefN P) :
    DefN (k := k) (fun v => P (Fin.snoc v (mPair tag (mPair (a.eval v) (b.eval v))))) := by
  have hP2 : DefN (k := k + 2)
      (fun w => P (Fin.snoc (fun i => w ⟨i.1, by omega⟩) (w (Fin.last (k + 1))))) := by
    obtain ⟨φ, e, hφ⟩ := hP
    refine ⟨shiftVars k 1 φ, fun i => e (i - 1), fun w =>
      (hφ (Fin.snoc (fun i => w ⟨i.1, by omega⟩) (w (Fin.last (k + 1))))).trans ?_⟩
    refine Holds_shiftVars k 1 φ _ _ (fun i hi => by
      have h1 : i < k + 1 := by omega
      have h2 : i < k + 2 := by omega
      simp [hi, h1, h2, Fin.snoc]) (fun i hi => ?_)
    by_cases he : i = k
    · subst he
      have h1 : i < i + 1 := by omega
      have h2 : i + 1 < i + 2 := by omega
      simp [Fin.snoc, Fin.last]
    · have h1 : ¬ i < k + 1 := by omega
      have h2 : ¬ i + 1 < k + 2 := by omega
      simp [h1, h2]
  have h := defN_ex (defN_and (defN_mPair (M := M) (k := k + 1) a.wk b.wk (.var (Fin.last k)))
    (defN_ex (defN_and (defN_mPair (M := M) (k := k + 2) (.const tag) (.var (Fin.last k).castSucc)
      (.var (Fin.last (k + 1)))) hP2)))
  refine defN_of_iff h fun v => ?_
  simp only [PExpr.eval, PExpr.wk_eval, Fin.snoc_last, Fin.snoc_castSucc, exists_eq_left]
  exact Iff.of_eq (congrArg P (funext (Fin.lastCases (by simp) fun i => by
    rw [Fin.snoc_castSucc, snoc_lt _ _ i.1 _ (by omega), snoc_lt _ _ i.1 _ i.2, Fin.snoc_castSucc])))

lemma m_prov_add_num (a b : M) : mProv (mEqC (mAddC (mNum a) (mNum b)) (mNum (a + b))) := by
  have hdef : Def1 (fun y : M => mProv (mEqC (mAddC (mNum a) (mNum y)) (mNum (a + y)))) := by
    -- `∃ ub uab, mIsNum y ub ∧ mIsNum (a + y) uab ∧ mProv (mEqC (mAddC (mNum a) ub) uab)`
    have h1 := defN_withPair (k := 3) (mOfNat 3) (.const (mNum a)) (.var ⟨1, by omega⟩) _
      (defN_withPair (k := 4) (mOfNat 1) (.var ⟨3, by omega⟩) (.var ⟨2, by omega⟩) _
        (defN_mProv (k := 5) (.var ⟨4, by omega⟩)))
    have h2 := defN_ex (defN_ex (defN_and (defN_mIsNum (k := 3) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_and (defN_mIsNum (.add (.const a) (.var ⟨0, by omega⟩)) (.var ⟨2, by omega⟩)) h1)))
    exact def1_of_defN (by exact defN_of_iff h2 fun _ => by simp +arith only [cast_eq, PExpr.eval, Fin.snoc, Fin.castLT_mk, ↓reduceDIte, mIsNum_eq_mNum, mAddC, mEqC]; simp only [exists_and_left, exists_eq_left]; rfl)
  refine hdef.ind ?_ (fun y ih => ?_) b
  · simpa only [mNum_zero, add_zero] using m_prov_ax_addZero (mIsTerm_mNum a)
  · simp only [mNum_succ, ← add_assoc]
    exact m_prov_eq_trans
      (mIsTerm_add (mIsTerm_mNum a) (mIsTerm_succ (mIsTerm_mNum y)))
      (mIsTerm_succ (mIsTerm_add (mIsTerm_mNum a) (mIsTerm_mNum y)))
      (mIsTerm_succ (mIsTerm_mNum (a + y)))
      (m_prov_ax_addSucc (mIsTerm_mNum a) (mIsTerm_mNum y))
      (m_prov_cong_succ (mIsTerm_add (mIsTerm_mNum a) (mIsTerm_mNum y))
        (mIsTerm_mNum (a + y)) ih)

lemma m_prov_mul_num (a b : M) : mProv (mEqC (mMulC (mNum a) (mNum b)) (mNum (a * b))) := by
  have hdef : Def1 (fun y : M => mProv (mEqC (mMulC (mNum a) (mNum y)) (mNum (a * y)))) := by
    have h1 := defN_withPair (k := 3) (mOfNat 4) (.const (mNum a)) (.var ⟨1, by omega⟩) _
      (defN_withPair (k := 4) (mOfNat 1) (.var ⟨3, by omega⟩) (.var ⟨2, by omega⟩) _
        (defN_mProv (k := 5) (.var ⟨4, by omega⟩)))
    have h2 := defN_ex (defN_ex (defN_and (defN_mIsNum (k := 3) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
      (defN_and (defN_mIsNum (.mul (.const a) (.var ⟨0, by omega⟩)) (.var ⟨2, by omega⟩)) h1)))
    exact def1_of_defN (by exact defN_of_iff h2 fun _ => by simp +arith only [cast_eq, PExpr.eval, Fin.snoc, Fin.castLT_mk, ↓reduceDIte, mIsNum_eq_mNum, mMulC, mEqC]; simp only [exists_and_left, exists_eq_left]; rfl)
  refine hdef.ind ?_ (fun y ih => ?_) b
  · simpa only [mNum_zero, mul_zero] using m_prov_ax_mulZero (mIsTerm_mNum a)
  · simp only [mNum_succ, mul_add, mul_one]
    have t1 := mIsTerm_mNum a; have t2 := mIsTerm_mNum y; have t3 := mIsTerm_mNum (a * y)
    exact m_prov_eq_trans (mIsTerm_mul t1 (mIsTerm_succ t2)) (mIsTerm_add (mIsTerm_mul t1 t2) t1)
      (mIsTerm_mNum (a * y + a))
      (m_prov_ax_mulSucc t1 t2)
      (m_prov_eq_trans (mIsTerm_add (mIsTerm_mul t1 t2) t1) (mIsTerm_add t3 t1)
        (mIsTerm_mNum (a * y + a))
        (m_prov_cong_add (mIsTerm_mul t1 t2) t3 t1 t1 ih (m_prov_eqRefl t1))
        (m_prov_add_num (a * y) a))

/-- Formalized bounded universal introduction inside `mProv`:
if `∀ a < z, mProv (φ[x := mNum a])`, then `mProv (∀ x, (∃ w, tc = x + S w) → φ)` whenever
`mProv (tc = mNum z)` and `w` is not free in `φ` (`x ≠ w`). -/
lemma m_prov_ball_num {φ x w tc z : M} (hφ : mIsForm φ) (hxw : x ≠ w) (hnfw : mNotFree φ w)
    (htc : mIsTerm tc) (htc_cl : ∀ y : M, mNotInT tc y)
    (hteq : mProv (mEqC tc (mNum z)))
    (hall : ∀ a : M, mLt a z → ∃ r : M, mSubstF φ x (mNum a) r ∧ mIsForm r ∧ mProv r) :
    mProv (mAllC x (mImpC (mExC w (mEqC tc (mAddC (mVarC x) (mSuccC (mVarC w))))) φ)) := by
  let vx := mVarC x; let vw := mVarC w
  have tvx := mIsTerm_var x; have tvw := mIsTerm_var w
  let rhs := mAddC vx (mSuccC vw)
  have trhs : mIsTerm rhs := mIsTerm_add tvx (mIsTerm_succ tvw)
  -- First prove by `Def1.ind` on `y : M`:
  -- `mLe y z → mProv (∀ x, ∀ w, mNum y = x + S w → φ)`
  let P (y : M) : Prop :=
    mLe y z → mProv (mAllC x (mAllC w (mImpC (mEqC (mNum y) rhs) φ)))
  have hP : Def1 P := by
    have hcore := defN_withPair (k := 2) (mOfNat 1) (.var ⟨1, by omega⟩) (.const rhs) _
      (defN_withPair (k := 3) (mOfNat 2) (.var ⟨2, by omega⟩) (.const φ) _
        (defN_withPair (k := 4) (mOfNat 3) (.const w) (.var ⟨3, by omega⟩) _
          (defN_withPair (k := 5) (mOfNat 3) (.const x) (.var ⟨4, by omega⟩) _
            (defN_mProv (k := 6) (.var ⟨5, by omega⟩)))))
    have hex := defN_ex (defN_and (defN_mIsNum (k := 2) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩)) hcore)
    exact def1_of_defN (P := P) (by
      exact defN_of_iff (defN_imp (defN_le (k := 1) (.var 0) (.const z)) hex) fun _ =>
        imp_congr_right fun _ => by
          simp +arith only [cast_eq, PExpr.eval, Fin.snoc, Fin.castLT_mk, ↓reduceDIte,
            mIsNum_eq_mNum, mEqC, mImpC, mAllC, exists_eq_left]; rfl)
  have hmain : mProv (mAllC x (mAllC w (mImpC (mEqC (mNum z) rhs) φ))) := by
    have hP0 : mProv (mAllC x (mAllC w (mImpC (mEqC (mNum 0) rhs) φ))) := by
      rw [mNum_zero]
      have tas : mProv (mEqC rhs (mSuccC (mAddC vx vw))) := m_prov_ax_addSucc tvx tvw
      have tsnz : mProv (mNegC (mEqC (mSuccC (mAddC vx vw)) mZeroC)) :=
        m_prov_ax_succNeZero (mIsTerm_add tvx tvw)
      have hne : mProv (mNegC (mEqC mZeroC rhs)) := by
        -- `0 = rhs -> S(x+w) = 0`: use `eq_trans_imp` with `S(x+w) = rhs` and `rhs = 0`?
        -- Simpler: `0 = rhs` + `rhs = S(x+w)` -> `0 = S(x+w)` -> `S(x+w) = 0` via `eqSubst`.
        let q := x + w + 1
        have hsub1 : mSubstF (mEqC (mVarC q) mZeroC) q mZeroC (mEqC mZeroC mZeroC) :=
          mSubstF_eq (mSubstT_var_self q mIsTerm_zero) (mSubstT_zero q mIsTerm_zero)
        have hsub2 : mSubstF (mEqC (mVarC q) mZeroC) q (mSuccC (mAddC vx vw))
            (mEqC (mSuccC (mAddC vx vw)) mZeroC) :=
          mSubstF_eq (mSubstT_var_self q (mIsTerm_succ (mIsTerm_add tvx tvw)))
            (mSubstT_zero q (mIsTerm_succ (mIsTerm_add tvx tvw)))
        have hflip : mProv (mImpC (mEqC mZeroC (mSuccC (mAddC vx vw)))
            (mEqC (mSuccC (mAddC vx vw)) mZeroC)) :=
          m_prov_mp (m_prov_swap (mIsForm_eq mIsTerm_zero (mIsTerm_succ (mIsTerm_add tvx tvw)))
            (mIsForm_eq mIsTerm_zero mIsTerm_zero)
            (mIsForm_eq (mIsTerm_succ (mIsTerm_add tvx tvw)) mIsTerm_zero)
            (m_prov_eqSubst hsub1 hsub2)) (m_prov_eqRefl mIsTerm_zero)
        have htr : mProv (mImpC (mEqC mZeroC rhs) (mEqC mZeroC (mSuccC (mAddC vx vw)))) :=
          m_prov_mp (m_prov_eq_trans_imp mIsTerm_zero trhs (mIsTerm_succ (mIsTerm_add tvx tvw))) tas
        have tsxw := mIsTerm_succ (mIsTerm_add tvx tvw)
        exact m_prov_syl (mIsForm_eq mIsTerm_zero trhs) (mIsForm_eq tsxw mIsTerm_zero) mIsForm_bot
          (m_prov_syl (mIsForm_eq mIsTerm_zero trhs) (mIsForm_eq mIsTerm_zero tsxw)
            (mIsForm_eq tsxw mIsTerm_zero) htr hflip) tsnz
      exact m_prov_gen x (m_prov_gen w (m_prov_syl (mIsForm_eq mIsTerm_zero trhs) mIsForm_bot hφ
        hne (m_prov_exfalso hφ)))
    have hPs : ∀ y : M, P y → P (y + 1) := fun y ih hle => by
      rw [mNum_succ]
      have hlt : mLt y z := let ⟨t, et⟩ := hle; ⟨t, by rw [et]; ring⟩
      have hih : mProv (mAllC x (mAllC w (mImpC (mEqC (mNum y) rhs) φ))) :=
        ih (let ⟨t, et⟩ := hle; ⟨t + 1, by rw [et]; ring⟩)
      let ny := mNum y; have tny := mIsTerm_mNum y; have tsny := mIsTerm_succ tny
      let ψ := mImpC (mEqC (mSuccC ny) rhs) φ
      let rhs0 := mAddC vx (mSuccC mZeroC)
      let rhss := mAddC vx (mSuccC (mSuccC vw))
      let ψ0 := mImpC (mEqC (mSuccC ny) rhs0) φ
      let ψs := mImpC (mEqC (mSuccC ny) rhss) φ
      have hsub0 : mSubstF ψ w mZeroC ψ0 :=
        mSubstF_imp (mSubstF_eq (mSubstT_succ (mSubstT_of_notInT (mNotInT_mNum y w) mIsTerm_zero))
          (mSubstT_add (mSubstT_var_ne hxw mIsTerm_zero)
            (mSubstT_succ (mSubstT_var_self w mIsTerm_zero))))
          (mSubstF_of_notFree hnfw mIsTerm_zero)
      have tsw := mIsTerm_succ tvw
      have hsubs : mSubstF ψ w (mSuccC vw) ψs :=
        mSubstF_imp (mSubstF_eq (mSubstT_succ (mSubstT_of_notInT (mNotInT_mNum y w) tsw))
          (mSubstT_add (mSubstT_var_ne hxw tsw) (mSubstT_succ (mSubstT_var_self w tsw))))
          (mSubstF_of_notFree hnfw tsw)
      -- Prove `mProv ψ0`: `rhs0 = S(x + 0) = S x`, so `S ny = rhs0 -> S ny = S x -> ny = x -> φ`
      have h_rhs0 : mProv (mEqC rhs0 (mSuccC vx)) :=
        m_prov_eq_trans (mIsTerm_add tvx (mIsTerm_succ mIsTerm_zero))
          (mIsTerm_succ (mIsTerm_add tvx mIsTerm_zero)) (mIsTerm_succ tvx)
          (m_prov_ax_addSucc tvx mIsTerm_zero)
          (m_prov_cong_succ (mIsTerm_add tvx mIsTerm_zero) tvx (m_prov_ax_addZero tvx))
      obtain ⟨φy, hφy_sub, hφy_f, hφy_prov⟩ := hall y hlt
      have heq_to_φ : mProv (mImpC (mEqC ny vx) φ) :=
        m_prov_mp (m_prov_swap (mIsForm_eq tny tvx) hφy_f hφ
          (m_prov_eqSubst hφy_sub (mSubstF_self hφ x))) hφy_prov
      have trhs0 := mIsTerm_add tvx (mIsTerm_succ mIsTerm_zero)
      have hp0 : mProv ψ0 :=
        m_prov_syl (mIsForm_eq tsny trhs0) (mIsForm_eq tsny (mIsTerm_succ tvx)) hφ
          (m_prov_mp (m_prov_eq_trans_imp tsny trhs0 (mIsTerm_succ tvx)) h_rhs0)
          (m_prov_syl (mIsForm_eq tsny (mIsTerm_succ tvx)) (mIsForm_eq tny tvx) hφ
            (m_prov_ax_succInj tny tvx) heq_to_φ)
      -- Prove `mProv ψs`: `rhss = S rhs`, so `S ny = rhss -> S ny = S rhs -> ny = rhs -> φ` (by `hih`)
      have h_rhss : mProv (mEqC rhss (mSuccC rhs)) := m_prov_ax_addSucc tvx tsw
      have hih_xw : mProv (mImpC (mEqC ny rhs) φ) := by
        have s1 : mSubstF (mAllC w (mImpC (mEqC ny rhs) φ)) x vx
            (mAllC w (mImpC (mEqC ny rhs) φ)) :=
          mSubstF_all_ne (Ne.symm hxw) (mNotInT_var hxw)
            (mSubstF_imp (mSubstF_eq (mSubstT_of_notInT (mNotInT_mNum y x) tvx)
              (mSubstT_add (mSubstT_var_self x tvx) (mSubstT_succ (mSubstT_var_ne (Ne.symm hxw) tvx))))
              (mSubstF_self hφ x))
        have s2 : mSubstF (mImpC (mEqC ny rhs) φ) w vw (mImpC (mEqC ny rhs) φ) :=
          mSubstF_self (mIsForm_imp (mIsForm_eq tny trhs) hφ) w
        exact m_prov_mp (m_prov_allElim s2) (m_prov_mp (m_prov_allElim s1) hih)
      have trhss := mIsTerm_add tvx (mIsTerm_succ tsw)
      have hps : mProv ψs :=
        m_prov_syl (mIsForm_eq tsny trhss) (mIsForm_eq tsny (mIsTerm_succ trhs)) hφ
          (m_prov_mp (m_prov_eq_trans_imp tsny trhss (mIsTerm_succ trhs)) h_rhss)
          (m_prov_syl (mIsForm_eq tsny (mIsTerm_succ trhs)) (mIsForm_eq tny trhs) hφ
            (m_prov_ax_succInj tny trhs) hih_xw)
      have hψf : mIsForm ψ := mIsForm_imp (mIsForm_eq tsny trhs) hφ
      have hψsf : mIsForm ψs := mIsForm_imp (mIsForm_eq tsny (mIsTerm_add tvx (mIsTerm_succ tsw))) hφ
      have hstep : mProv (mAllC w (mImpC ψ ψs)) := m_prov_gen w (m_prov_wk hψf hψsf hps)
      exact m_prov_gen x (m_prov_mp (m_prov_mp (m_prov_ind hsub0 hsubs) hp0) hstep)
    exact hP.ind (fun _ => hP0) hPs z ⟨0, by ring⟩
  -- Convert `∀ x, ∀ w, mNum z = rhs → φ` to `∀ x, (∃ w, mNum z = rhs) → φ`
  have tnz := mIsTerm_mNum z
  have h1 : mProv (mAllC w (mImpC (mEqC (mNum z) rhs) φ)) :=
    m_prov_mp (m_prov_allElim (mSubstF_self
      (mIsForm_all w (mIsForm_imp (mIsForm_eq tnz trhs) hφ)) x)) hmain
  have h2 : mProv (mAllC x (mImpC (mExC w (mEqC (mNum z) rhs)) φ)) :=
    m_prov_gen x (m_prov_exElim (mIsForm_eq tnz trhs) hφ hnfw h1)
  -- Replace `mNum z` by `tc` via `eqSubst` with a fresh variable `q` not in `x, w, φ`.
  -- Find `q` not free in `φ` and `q ≠ x, q ≠ w`: `q := φ + x + w + 1`.
  have hnf_lt : ∀ f q : M, mIsForm f → mLt f q → mNotFree f q := fun f q hf hfq => by
    have hpr : ∀ p r : M, mLe r (mPair p r) := fun p r => by
      classical dsimp only [mPair]; split_ifs with hp
      · rcases m_zero_or_succ r with rfl | ⟨r', rfl⟩
        · exact (mNot_lt_zero p hp).elim
        · exact ⟨r' * (r' + 1) + p, by ring⟩
      · exact ⟨p * p + p, by ring⟩
    have hpl : ∀ p r : M, mLe p (mPair p r) := fun p r => by
      classical dsimp only [mPair]; split_ifs with hp
      · rcases hp with ⟨k, rfl⟩; exact ⟨(p + (k + 1)) * (p + (k + 1)), by ring⟩
      · exact ⟨p * p + r, by ring⟩
    obtain ⟨c, d, n, hnf, hallf⟩ := (mIsForm_iff f).mp hf
    have hd : DefN (k := 1) (fun v => mLt (v 0) (n + 1) →
        ∀ cur, mBetaRel c d (v 0) cur → mLt cur q → mNotFree cur q) := by
      have h := defN_all (defN_imp (defN_betaRel (k := 2) (.const c) (.const d)
        (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩))
        (defN_imp (defN_lt (.var ⟨1, by omega⟩) (.const q))
          (defN_mNotFree (.var ⟨1, by omega⟩) (.const q))))
      exact defN_of_iff (defN_imp (defN_lt (k := 1) (.var 0) (.const (n + 1))) h) fun _ =>
      imp_congr_right fun _ => forall_congr' fun _ => by
        have h0 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨0, by omega⟩ = u 0 :=
          fun u c0 => snoc_lt u c0 0 _ (by omega)
        have h1 : ∀ (u : Fin 1 → M) (c0 : M), Fin.snoc (α := fun _ => M) u c0 ⟨1, by omega⟩ = c0 :=
          fun u c0 => snoc_eq_last u c0 _
        dsimp only [PExpr.eval]; rw [h0, h1]
    exact DefN.strong_ind (P := fun k => mLt k (n + 1) → ∀ cur, mBetaRel c d k cur → mLt cur q → mNotFree cur q) hd (fun k ih hk cur hcur hcq => by
      obtain ⟨cur', hcur', hs⟩ := hallf k hk; rw [m_beta_unique hcur hcur'] at hcq ⊢
      rcases hs with rfl | ⟨a, b, ha, hb, rfl⟩ |
          ⟨a, b, ⟨j₁, hj₁, hb₁⟩, ⟨j₂, hj₂, hb₂⟩, rfl⟩ | ⟨y, a, ⟨j, hj, hbj⟩, rfl⟩
      · exact mNotFree_bot q
      · have hab := mLt_of_le_of_lt (hpr _ (mPair a b)) hcq
        exact mNotFree_eq (mNotInT_of_lt ha (mLt_of_le_of_lt (hpl a b) hab))
          (mNotInT_of_lt hb (mLt_of_le_of_lt (hpr a b) hab))
      · have hab := mLt_of_le_of_lt (hpr _ (mPair a b)) hcq
        exact mNotFree_imp (ih j₁ hj₁ (mLt_trans hj₁ hk) a hb₁ (mLt_of_le_of_lt (hpl a b) hab))
          (ih j₂ hj₂ (mLt_trans hj₂ hk) b hb₂ (mLt_of_le_of_lt (hpr a b) hab))
      · have hya := mLt_of_le_of_lt (hpr _ (mPair y a)) hcq
        by_cases hyq : y = q
        · subst hyq
          have haf : mIsForm a := (mIsForm_iff a).mpr ⟨c, d, j, hbj, fun idx hi =>
            hallf idx (mLt_of_lt_of_le hi (let ⟨t, et⟩ := hj; let ⟨t2, et2⟩ := hk; ⟨t + t2 + 1, by rw [et2, et]; ring⟩))⟩
          exact mNotFree_all_self y haf
        · exact mNotFree_all_ne hyq
            (ih j hj (mLt_trans hj hk) a hbj (mLt_of_le_of_lt (hpr y a) hya)))
      n ⟨0, by ring⟩ f hnf hfq
  let q : M := φ + x + w + 1
  have hxq : x ≠ q := fun e => mLt_irrefl x ⟨φ + w, by convert e using 1; ring⟩
  have hwq : w ≠ q := fun e => mLt_irrefl w ⟨φ + x, by convert e using 1; ring⟩
  have hφq : mNotFree φ q := hnf_lt φ q hφ ⟨x + w, by ring⟩
  let tpl := mAllC x (mImpC (mExC w (mEqC (mVarC q) rhs)) φ)
  have htpl : ∀ u : M, mIsTerm u → (∀ y, mNotInT u y) →
      mSubstF tpl q u (mAllC x (mImpC (mExC w (mEqC u rhs)) φ)) := fun u hu hcl =>
    mSubstF_all_ne hxq (hcl x) (mSubstF_imp
      (mSubstF_ex_ne hwq (hcl w) (mSubstF_eq (mSubstT_var_self q hu)
        (mSubstT_add (mSubstT_var_ne hxq hu) (mSubstT_succ (mSubstT_var_ne hwq hu)))))
      (mSubstF_of_notFree hφq hu))
  exact m_prov_mp (m_prov_mp (m_prov_eqSubst (htpl (mNum z) tnz (mNotInT_mNum z))
    (htpl tc htc htc_cl)) (m_prov_eq_symm htc tnz hteq)) h2

/-! ### Uniform formalized `Σ₁`-completeness for `S1` (giving Hilbert-Bernays D3 in 3 lines.) -/

noncomputable def TExpr.mCode (base : ℕ) {k : ℕ} (ρ : Fin k → Option M) : TExpr k → M
  | .var i => match ρ i with | none => mVarC (mOfNat (base + i.1)) | some a => mNum a
  | .nat n => mOfNat (numeral n).code
  | .add a b => mAddC (a.mCode base ρ) (b.mCode base ρ)
  | .mul a b => mMulC (a.mCode base ρ) (b.mCode base ρ)

noncomputable def S1.mCode (base : ℕ) : {k : ℕ} → (Fin k → Option M) → S1 k → M
  | _, ρ, .eq a b => mEqC (a.mCode base ρ) (b.mCode base ρ)
  | _, ρ, .and p q => mAndC (p.mCode base ρ) (q.mCode base ρ)
  | _, ρ, .or p q => mOrC (p.mCode base ρ) (q.mCode base ρ)
  | k, ρ, .ex p => mExC (mOfNat (base + k)) (p.mCode base (Fin.snoc ρ none))
  | k, ρ, .ball t p =>
    mAllC (mOfNat (base + k)) (mImpC
      (mExC (mOfNat (base + k + 1)) (mEqC (t.mCode base ρ)
        (mAddC (mVarC (mOfNat (base + k))) (mSuccC (mVarC (mOfNat (base + k + 1)))))))
      (p.mCode base (Fin.snoc ρ none)))

lemma TExpr.mCode_isTerm (base : ℕ) {k : ℕ} (ρ : Fin k → Option M) (e : TExpr k) :
    mIsTerm (e.mCode base ρ) := by
  induction e with
  | var i => dsimp only [TExpr.mCode]; cases ρ i with | none => exact mIsTerm_var _ | some a => exact mIsTerm_mNum a
  | nat n => exact mIsTerm_code (numeral n)
  | add _ _ i1 i2 => exact mIsTerm_add i1 i2
  | mul _ _ i1 i2 => exact mIsTerm_mul i1 i2

lemma TExpr.mCode_notInT (base : ℕ) {k : ℕ} (ρ : Fin k → Option M) (e : TExpr k) {y : M}
    (hy : ∀ i : Fin k, ρ i = none → mOfNat (base + i.1) ≠ y) :
    mNotInT (e.mCode base ρ) y := by
  induction e with
  | var i =>
    dsimp only [TExpr.mCode]
    cases h : ρ i with
    | none => exact mNotInT_var (hy i h)
    | some a => exact mNotInT_mNum a y
  | nat n => dsimp only [TExpr.mCode]; rw [← mNum_ofNat]; exact mNotInT_mNum (mOfNat n) y
  | add _ _ i1 i2 => exact mNotInT_add i1 i2
  | mul _ _ i1 i2 => exact mNotInT_mul i1 i2

lemma S1.mCode_isForm (base : ℕ) : ∀ {k : ℕ} (ρ : Fin k → Option M) (s : S1 k),
    mIsForm (s.mCode base ρ)
  | _, ρ, .eq a b => mIsForm_eq (a.mCode_isTerm base ρ) (b.mCode_isTerm base ρ)
  | _, ρ, .and p q => mIsForm_and (p.mCode_isForm base ρ) (q.mCode_isForm base ρ)
  | _, ρ, .or p q => mIsForm_or (p.mCode_isForm base ρ) (q.mCode_isForm base ρ)
  | _, _, .ex p => mIsForm_ex _ (p.mCode_isForm base _)
  | _, ρ, .ball t p =>
    mIsForm_all _ (mIsForm_imp (mIsForm_ex _ (mIsForm_eq (t.mCode_isTerm base ρ)
      (mIsTerm_add (mIsTerm_var _) (mIsTerm_succ (mIsTerm_var _))))) (p.mCode_isForm base _))

lemma S1.mCode_notFree (base : ℕ) {k : ℕ} (s : S1 k) :
    ∀ (ρ : Fin k → Option M) {y : M},
      (∀ i : Fin k, ρ i = none → mOfNat (base + i.1) ≠ y) → mNotFree (s.mCode base ρ) y := by
  induction s with
  | eq a b => intro ρ y hy; exact mNotFree_eq (a.mCode_notInT base ρ hy) (b.mCode_notInT base ρ hy)
  | and _ _ i1 i2 =>
    intro ρ y hy; exact mNotFree_neg (mNotFree_imp (i1 ρ hy) (mNotFree_neg (i2 ρ hy)))
  | or _ _ i1 i2 => intro ρ y hy; exact mNotFree_imp (mNotFree_neg (i1 ρ hy)) (i2 ρ hy)
  | @ex k p ih =>
    intro ρ y hy; refine mNotFree_neg ?_
    by_cases he : mOfNat (base + k) = y
    · exact he ▸ mNotFree_all_self _ (mIsForm_neg (p.mCode_isForm base _))
    · refine mNotFree_all_ne he (mNotFree_neg (ih _ (Fin.lastCases (fun _ => he) fun i hi => ?_)))
      rw [Fin.snoc_castSucc] at hi; exact hy i hi
  | @ball k t p ih =>
    intro ρ y hy
    by_cases he : mOfNat (base + k) = y
    · exact he ▸ mNotFree_all_self _ (mIsForm_imp
        (mIsForm_ex _ (mIsForm_eq (t.mCode_isTerm base ρ)
          (mIsTerm_add (mIsTerm_var _) (mIsTerm_succ (mIsTerm_var _)))))
        (p.mCode_isForm base _))
    · refine mNotFree_all_ne he (mNotFree_imp (mNotFree_neg ?_) ?_)
      · by_cases he2 : mOfNat (base + k + 1) = y
        · exact he2 ▸ mNotFree_all_self _ (mIsForm_neg (mIsForm_eq (t.mCode_isTerm base ρ)
            (mIsTerm_add (mIsTerm_var _) (mIsTerm_succ (mIsTerm_var _)))))
        · exact mNotFree_all_ne he2 (mNotFree_neg (mNotFree_eq (t.mCode_notInT base ρ hy)
            (mNotInT_add (mNotInT_var he) (mNotInT_succ (mNotInT_var he2)))))
      · refine ih _ (Fin.lastCases (fun _ => he) fun i hi => ?_)
        rw [Fin.snoc_castSucc] at hi; exact hy i hi

lemma TExpr.mCode_subst (base : ℕ) {k : ℕ} (ρ : Fin k → Option M) (j : Fin k) (a : M)
    (hj : ρ j = none) (e : TExpr k) :
    mSubstT (e.mCode base ρ) (mOfNat (base + j.1)) (mNum a)
      (e.mCode base (Function.update ρ j (some a))) := by
  have hu := mIsTerm_mNum a
  induction e with
  | var i =>
    dsimp only [TExpr.mCode]
    by_cases hij : i = j
    · subst hij; simp only [Function.update_self, hj]; exact mSubstT_var_self _ hu
    · rw [Function.update_of_ne hij]
      cases ρ i with
      | none =>
        have hne : base + i.1 ≠ base + j.1 := fun e => hij (Fin.ext (by omega))
        exact mSubstT_var_ne (fun e => hne (mOfNat_injective e)) hu
      | some c => exact mSubstT_of_notInT (mNotInT_mNum c _) hu
  | nat n => dsimp only [TExpr.mCode]; rw [← mNum_ofNat]; exact mSubstT_of_notInT (mNotInT_mNum _ _) hu
  | add _ _ i1 i2 => exact mSubstT_add i1 i2
  | mul _ _ i1 i2 => exact mSubstT_mul i1 i2

lemma S1.mCode_subst (base : ℕ) {k : ℕ} (s : S1 k) :
    ∀ (ρ : Fin k → Option M) (j : Fin k) (a : M), ρ j = none →
      mSubstF (s.mCode base ρ) (mOfNat (base + j.1)) (mNum a)
        (s.mCode base (Function.update ρ j (some a))) := by
  induction s with
  | eq t1 t2 =>
    intro ρ j a hj; exact mSubstF_eq (t1.mCode_subst base ρ j a hj) (t2.mCode_subst base ρ j a hj)
  | and _ _ i1 i2 => intro ρ j a hj; exact mSubstF_and (i1 ρ j a hj) (i2 ρ j a hj)
  | or _ _ i1 i2 => intro ρ j a hj; exact mSubstF_or (i1 ρ j a hj) (i2 ρ j a hj)
  | @ex k p ih =>
    intro ρ j a hj
    have hne : (mOfNat (base + k) : M) ≠ mOfNat (base + j.1) := fun e => by have := mOfNat_injective e; have := j.2; omega
    have hsn : Function.update (Fin.snoc (α := fun _ => Option M) ρ none) j.castSucc (some a) =
        Fin.snoc (α := fun _ => Option M) (Function.update ρ j (some a)) none :=
      funext fun r => Fin.lastCases (by rw [Function.update_of_ne ((ne_of_lt j.castSucc_lt_last).symm), Fin.snoc_last, Fin.snoc_last]) (fun i => by
        by_cases h : i = j
        · subst h; rw [Function.update_self, Fin.snoc_castSucc, Function.update_self]
        · have hc : i.castSucc ≠ j.castSucc := fun e => h (Fin.castSucc_inj.mp e)
          rw [Function.update_of_ne hc, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.update_of_ne h]) r
    refine mSubstF_ex_ne hne (mNotInT_mNum a _) ?_
    rw [← hsn]; exact ih (Fin.snoc ρ none) j.castSucc a (by simp [Fin.snoc_castSucc, hj])
  | @ball k t p ih =>
    intro ρ j a hj
    have hne1 : (mOfNat (base + k) : M) ≠ mOfNat (base + j.1) := fun e => by have := mOfNat_injective e; have := j.2; omega
    have hne2 : (mOfNat (base + k + 1) : M) ≠ mOfNat (base + j.1) := fun e => by have := mOfNat_injective e; have := j.2; omega
    have hu := mIsTerm_mNum a
    have hsn : Function.update (Fin.snoc (α := fun _ => Option M) ρ none) j.castSucc (some a) =
        Fin.snoc (α := fun _ => Option M) (Function.update ρ j (some a)) none :=
      funext fun r => Fin.lastCases (by rw [Function.update_of_ne ((ne_of_lt j.castSucc_lt_last).symm), Fin.snoc_last, Fin.snoc_last]) (fun i => by
        by_cases h : i = j
        · subst h; rw [Function.update_self, Fin.snoc_castSucc, Function.update_self]
        · have hc : i.castSucc ≠ j.castSucc := fun e => h (Fin.castSucc_inj.mp e)
          rw [Function.update_of_ne hc, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.update_of_ne h]) r
    refine mSubstF_all_ne hne1 (mNotInT_mNum a _) (mSubstF_imp
      (mSubstF_ex_ne hne2 (mNotInT_mNum a _) (mSubstF_eq (t.mCode_subst base ρ j a hj)
        (mSubstT_add (mSubstT_var_ne hne1 hu) (mSubstT_succ (mSubstT_var_ne hne2 hu))))) ?_)
    rw [← hsn]; exact ih (Fin.snoc ρ none) j.castSucc a (by simp [Fin.snoc_castSucc, hj])

lemma TExpr.mCode_prov (base : ℕ) {k : ℕ} (v : Fin k → M) (e : TExpr k) :
    mProv (mEqC (e.mCode base (fun i => some (v i))) (mNum (e.eval v))) := by
  induction e with
  | var i => exact m_prov_eqRefl (mIsTerm_mNum (v i))
  | nat n => dsimp only [TExpr.mCode, TExpr.eval]; rw [mNum_ofNat]; exact m_prov_eqRefl (mIsTerm_code _)
  | add a b i1 i2 =>
    exact m_prov_eq_trans
      (mIsTerm_add (a.mCode_isTerm base _) (b.mCode_isTerm base _))
      (mIsTerm_add (mIsTerm_mNum _) (mIsTerm_mNum _))
      (mIsTerm_mNum _)
      (m_prov_cong_add (a.mCode_isTerm base _) (mIsTerm_mNum _)
        (b.mCode_isTerm base _) (mIsTerm_mNum _) i1 i2)
      (m_prov_add_num (a.eval v) (b.eval v))
  | mul a b i1 i2 =>
    exact m_prov_eq_trans
      (mIsTerm_mul (a.mCode_isTerm base _) (b.mCode_isTerm base _))
      (mIsTerm_mul (mIsTerm_mNum _) (mIsTerm_mNum _))
      (mIsTerm_mNum _)
      (m_prov_cong_mul (a.mCode_isTerm base _) (mIsTerm_mNum _)
        (b.mCode_isTerm base _) (mIsTerm_mNum _) i1 i2)
      (m_prov_mul_num (a.eval v) (b.eval v))

/-- Formalized `Σ₁`-completeness in every `PAModel M`. -/
theorem S1.sigma1_complete (base : ℕ) {k : ℕ} (s : S1 k) :
    ∀ (v : Fin k → M), s.eval v → mProv (s.mCode base (fun i => some (v i))) := by
  induction s with
  | eq a b =>
    intro v h
    have ha := a.mCode_prov base v; have hb := b.mCode_prov base v
    rw [h] at ha
    exact m_prov_eq_trans (a.mCode_isTerm base _) (mIsTerm_mNum _) (b.mCode_isTerm base _)
      ha (m_prov_eq_symm (b.mCode_isTerm base _) (mIsTerm_mNum _) hb)
  | and p q i1 i2 =>
    intro v ⟨hp, hq⟩
    exact m_prov_andI (p.mCode_isForm base _) (q.mCode_isForm base _) (i1 v hp) (i2 v hq)
  | or p q i1 i2 =>
    intro v h
    exact h.elim (fun hp => m_prov_orI1 (p.mCode_isForm base _) (q.mCode_isForm base _) (i1 v hp))
      (fun hq => m_prov_orI2 (p.mCode_isForm base _) (q.mCode_isForm base _) (i2 v hq))
  | @ex k p ih =>
    intro v ⟨a, ha⟩
    have hsn : (fun i : Fin (k + 1) => some (Fin.snoc (α := fun _ => M) v a i)) =
        Function.update (Fin.snoc (α := fun _ => Option M) (fun i => some (v i)) none)
          (Fin.last k) (some a) :=
      funext fun r => Fin.lastCases (by rw [Fin.snoc_last, Function.update_self]) (fun i => by
        rw [Fin.snoc_castSucc, Function.update_of_ne (ne_of_lt i.castSucc_lt_last),
          Fin.snoc_castSucc]) r
    have hsub := p.mCode_subst base (Fin.snoc (fun i => some (v i)) none) (Fin.last k) a (by simp)
    rw [← hsn] at hsub
    exact m_prov_exI (p.mCode_isForm base _) hsub (p.mCode_isForm base _) (ih (Fin.snoc v a) ha)
  | @ball k t p ih =>
    intro v hall
    let ρ0 : Fin (k + 1) → Option M := Fin.snoc (fun i => some (v i)) none
    have hxw : (mOfNat (base + k) : M) ≠ mOfNat (base + k + 1) := fun e => by have := mOfNat_injective e; omega
    have hnfw : mNotFree (p.mCode base ρ0) (mOfNat (base + k + 1)) :=
      p.mCode_notFree base ρ0 (Fin.lastCases (fun _ => hxw) fun i hi => by
        simp [ρ0, Fin.snoc_castSucc] at hi)
    refine m_prov_ball_num (p.mCode_isForm base ρ0) hxw hnfw
      (t.mCode_isTerm base _) (fun y => t.mCode_notInT base _ fun i hi => by cases hi)
      (t.mCode_prov base v) (fun a ha => ?_)
    have hsn : (fun i : Fin (k + 1) => some (Fin.snoc (α := fun _ => M) v a i)) =
        Function.update ρ0 (Fin.last k) (some a) :=
      funext fun r => Fin.lastCases (by rw [Fin.snoc_last, Function.update_self]) (fun i => by
        rw [Fin.snoc_castSucc, Function.update_of_ne (ne_of_lt i.castSucc_lt_last)]
        exact (Fin.snoc_castSucc (α := fun _ => Option M) none (fun i => some (v i)) i).symm) r
    have hsub := p.mCode_subst base ρ0 (Fin.last k) a (by simp [ρ0])
    rw [← hsn] at hsub
    exact ⟨_, hsub, p.mCode_isForm base _, ih (Fin.snoc v a) (hall a ha)⟩

lemma TExpr.mCode_none (base : ℕ) {k : ℕ} (e : TExpr k) :
    e.mCode (M := M) base (fun _ => none) = mOfNat (e.toT base).code := by
  induction e with
  | var i => exact mVarC_ofNat (base + i.1)
  | nat _ => rfl
  | add a b i1 i2 => dsimp only [TExpr.mCode, TExpr.toT]; rw [i1, i2, mAddC_ofNat]
  | mul a b i1 i2 => dsimp only [TExpr.mCode, TExpr.toT]; rw [i1, i2, mMulC_ofNat]

lemma S1.mCode_none (base : ℕ) {k : ℕ} (s : S1 k) :
    s.mCode (M := M) base (fun _ => none) = mOfNat (s.toF base).code := by
  have hsn : ∀ r : ℕ, Fin.snoc (fun _ : Fin r => (none : Option M)) none = fun _ => none :=
    fun r => funext (Fin.lastCases (by simp) fun _ => by simp [Fin.snoc_castSucc])
  induction s with
  | eq a b => dsimp only [S1.mCode, S1.toF]; rw [a.mCode_none, b.mCode_none, mEqC_ofNat]
  | and _ _ i1 i2 => dsimp only [S1.mCode, S1.toF]; rw [i1, i2, mAndC_ofNat]
  | or _ _ i1 i2 => dsimp only [S1.mCode, S1.toF]; rw [i1, i2, mOrC_ofNat]
  | @ex r _ ih => dsimp only [S1.mCode, S1.toF]; rw [hsn r, ih, mExC_ofNat]
  | @ball r t _ ih =>
    dsimp only [S1.mCode, S1.toF]
    rw [hsn r, ih, t.mCode_none, mVarC_ofNat, mVarC_ofNat, mSuccC_ofNat, mAddC_ofNat,
      mEqC_ofNat, mExC_ofNat, mImpC_ofNat, mAllC_ofNat]

lemma S1.mCode_unary (base n : ℕ) (s : S1 1) :
    s.mCode (M := M) base (fun _ => some (mOfNat n)) =
      mOfNat ((s.toF base).subst base (numeral n)).code := by
  have hsub := s.mCode_subst (M := M) base (fun _ => none) 0 (mOfNat n) rfl
  have hupd : Function.update (fun _ : Fin 1 => (none : Option M)) 0 (some (mOfNat n)) =
      fun _ => some (mOfNat n) := funext fun i => by rw [Fin.eq_zero i]; simp
  rw [s.mCode_none, Fin.val_zero, Nat.add_zero, mNum_ofNat, hupd] at hsub
  exact mSubstF_code_unique (s.toF base) base (numeral n) hsub

end MetaInModel

/-! ### Standard-model (`ℕ`) soundness of `mProv` -/

lemma mIsTerm_nat {k : ℕ} (h : mIsTerm (M := ℕ) k) : ∃ t : Term, t.code = k :=
  mTrace_nat_elim (Q := fun k => ∃ t : Term, t.code = k) (fun _ _ ih hs => by
    rcases hs with ⟨x, rfl⟩ | rfl | ⟨a, pa, rfl⟩ | ⟨a, b, pa, pb, rfl | rfl⟩
    · exact ⟨.var x, by simp [mVarC, Term.code]⟩
    · exact ⟨.zero, by simp [mZeroC]⟩
    · obtain ⟨ta, rfl⟩ := ih a pa; exact ⟨.succ ta, by simp [mSuccC, Term.code]⟩
    · obtain ⟨ta, rfl⟩ := ih a pa; obtain ⟨tb, rfl⟩ := ih b pb; exact ⟨.add ta tb, by simp [mAddC, Term.code]⟩
    · obtain ⟨ta, rfl⟩ := ih a pa; obtain ⟨tb, rfl⟩ := ih b pb; exact ⟨.mul ta tb, by simp [mMulC, Term.code]⟩)
    ((mIsTerm_iff k).mp h)

lemma mNotInT_nat {k x : ℕ} (h : mNotInT (M := ℕ) k x) :
    ∃ t : Term, t.code = k ∧ x ∉ t.vars :=
  mTrace_nat_elim (Q := fun k => ∃ t : Term, t.code = k ∧ x ∉ t.vars) (fun _ _ ih hs => by
    rcases hs with ⟨y, hne, rfl⟩ | rfl | ⟨a, pa, rfl⟩ | ⟨a, b, pa, pb, rfl | rfl⟩
    · exact ⟨.var y, by simp [mVarC, Term.code], by simp [Term.vars, Ne.symm hne]⟩
    · exact ⟨.zero, rfl, by simp [Term.vars]⟩
    · obtain ⟨ta, rfl, h1⟩ := ih a pa; exact ⟨.succ ta, by simp [mSuccC, Term.code], h1⟩
    · obtain ⟨ta, rfl, h1⟩ := ih a pa; obtain ⟨tb, rfl, h2⟩ := ih b pb
      exact ⟨.add ta tb, by simp [mAddC, Term.code], by simp [Term.vars, h1, h2]⟩
    · obtain ⟨ta, rfl, h1⟩ := ih a pa; obtain ⟨tb, rfl, h2⟩ := ih b pb
      exact ⟨.mul ta tb, by simp [mMulC, Term.code], by simp [Term.vars, h1, h2]⟩)
    ((mNotInT_iff k x).mp h)

lemma mIsForm_nat {k : ℕ} (h : mIsForm (M := ℕ) k) : ∃ φ : Formula, φ.code = k :=
  mTrace_nat_elim (Q := fun k => ∃ φ : Formula, φ.code = k) (fun _ _ ih hs => by
    rcases hs with rfl | ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, pa, pb, rfl⟩ | ⟨y, a, pa, rfl⟩
    · exact ⟨.bot, rfl⟩
    · obtain ⟨ta, rfl⟩ := mIsTerm_nat ha; obtain ⟨tb, rfl⟩ := mIsTerm_nat hb
      exact ⟨.eq ta tb, by simp [mEqC, Formula.code]⟩
    · obtain ⟨fa, rfl⟩ := ih a pa; obtain ⟨fb, rfl⟩ := ih b pb; exact ⟨.imp fa fb, by simp [mImpC, Formula.code]⟩
    · obtain ⟨fa, rfl⟩ := ih a pa; exact ⟨.all y fa, by simp [mAllC, Formula.code]⟩)
    ((mIsForm_iff k).mp h)

lemma mNotFree_nat {k x : ℕ} (h : mNotFree (M := ℕ) k x) :
    ∃ φ : Formula, φ.code = k ∧ x ∉ φ.freeVars :=
  mTrace_nat_elim (Q := fun k => ∃ φ : Formula, φ.code = k ∧ x ∉ φ.freeVars) (fun _ _ ih hs => by
    rcases hs with rfl | ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, pa, pb, rfl⟩ |
        ⟨a, ha, rfl⟩ | ⟨y, a, _, pa, rfl⟩
    · exact ⟨.bot, rfl, by simp [Formula.freeVars]⟩
    · obtain ⟨ta, rfl, h1⟩ := mNotInT_nat ha; obtain ⟨tb, rfl, h2⟩ := mNotInT_nat hb
      exact ⟨.eq ta tb, by simp [mEqC, Formula.code], by simp [Formula.freeVars, h1, h2]⟩
    · obtain ⟨fa, rfl, h1⟩ := ih a pa; obtain ⟨fb, rfl, h2⟩ := ih b pb
      exact ⟨.imp fa fb, by simp [mImpC, Formula.code], by simp [Formula.freeVars, h1, h2]⟩
    · obtain ⟨fa, rfl⟩ := mIsForm_nat ha; exact ⟨.all x fa, by simp [mAllC, Formula.code], by simp [Formula.freeVars]⟩
    · obtain ⟨fa, rfl, h1⟩ := ih a pa; exact ⟨.all y fa, by simp [mAllC, Formula.code], by simp [Formula.freeVars, h1]⟩)
    ((mNotFree_iff k x).mp h)

lemma mSubstT_nat {k x u r : ℕ} (h : mSubstT (M := ℕ) k x u r) :
    ∃ t tu : Term, t.code = k ∧ tu.code = u ∧ (t.subst x tu).code = r := by
  obtain ⟨hu, ht⟩ := (mSubstT_iff k x u r).mp h
  obtain ⟨tu, rfl⟩ := mIsTerm_nat hu
  suffices H : ∀ p : ℕ, mTrace (M := ℕ) (StepSubstT x tu.code) p →
      ∃ t : Term, p = Nat.pair t.code (t.subst x tu).code by
    obtain ⟨t, hp⟩ := H _ ht
    simp only [mPair_nat, Nat.pair_eq_pair] at hp
    exact ⟨t, tu, hp.1.symm, rfl, hp.2.symm⟩
  intro p hp; refine mTrace_nat_elim (Q := fun p => ∃ t : Term, p = Nat.pair t.code (t.subst x tu).code) (fun _ _ ih hs => ?_) hp
  rcases hs with rfl | ⟨y, hne, rfl⟩ | rfl | ⟨a, ra, pa, rfl⟩ | ⟨a, ra, b, rb, pa, pb, rfl | rfl⟩
  · exact ⟨.var x, by simp [Term.subst, mVarC, Term.code]⟩
  · exact ⟨.var y, by simp [Term.subst, hne, mVarC, Term.code]⟩
  · exact ⟨.zero, by simp [mZeroC, Term.subst]⟩
  · obtain ⟨ta, e⟩ := ih _ pa; simp only [mPair_nat, Nat.pair_eq_pair] at e
    rcases e with ⟨rfl, rfl⟩; exact ⟨.succ ta, by simp [mSuccC, Term.subst, Term.code]⟩
  · obtain ⟨ta, ea⟩ := ih _ pa; obtain ⟨tb, eb⟩ := ih _ pb
    simp only [mPair_nat, Nat.pair_eq_pair] at ea eb
    rcases ea with ⟨rfl, rfl⟩; rcases eb with ⟨rfl, rfl⟩; exact ⟨.add ta tb, by simp [mAddC, Term.subst, Term.code]⟩
  · obtain ⟨ta, ea⟩ := ih _ pa; obtain ⟨tb, eb⟩ := ih _ pb
    simp only [mPair_nat, Nat.pair_eq_pair] at ea eb
    rcases ea with ⟨rfl, rfl⟩; rcases eb with ⟨rfl, rfl⟩; exact ⟨.mul ta tb, by simp [mMulC, Term.subst, Term.code]⟩

lemma mSubstF_nat {k x u r : ℕ} (h : mSubstF (M := ℕ) k x u r) :
    ∃ (φ : Formula) (tu : Term), φ.code = k ∧ tu.code = u ∧
      φ.Substitutable x tu ∧ (φ.subst x tu).code = r := by
  obtain ⟨hu, ht⟩ := (mSubstF_iff k x u r).mp h
  obtain ⟨tu, rfl⟩ := mIsTerm_nat hu
  suffices H : ∀ p : ℕ, mTrace (M := ℕ) (StepSubstF x tu.code) p →
      ∃ φ : Formula, φ.Substitutable x tu ∧ p = Nat.pair φ.code (φ.subst x tu).code by
    obtain ⟨φ, hs, hp⟩ := H _ ht
    simp only [mPair_nat, Nat.pair_eq_pair] at hp
    exact ⟨φ, tu, hp.1.symm, rfl, hs, hp.2.symm⟩
  intro p hp; refine mTrace_nat_elim (Q := fun p => ∃ φ : Formula, φ.Substitutable x tu ∧ p = Nat.pair φ.code (φ.subst x tu).code) (fun _ _ ih hs => ?_) hp
  rcases hs with rfl | ⟨a, ra, b, rb, ha, hb, rfl⟩ | ⟨a, ra, b, rb, pa, pb, rfl⟩ |
      ⟨a, ha, rfl⟩ | ⟨y, a, hne, hnf, rfl⟩ | ⟨y, a, ra, hne, hnt, pa, rfl⟩
  · exact ⟨.bot, trivial, by simp [mBotC, Formula.subst]⟩
  · obtain ⟨ta, tu₁, rfl, e1, rfl⟩ := mSubstT_nat ha
    obtain ⟨tb, tu₂, rfl, e2, rfl⟩ := mSubstT_nat hb
    cases term_code_injective e1; cases term_code_injective e2
    exact ⟨.eq ta tb, trivial, by simp [mEqC, Formula.subst, Formula.code]⟩
  · obtain ⟨fa, sa, ea⟩ := ih _ pa; obtain ⟨fb, sb, eb⟩ := ih _ pb
    simp only [mPair_nat, Nat.pair_eq_pair] at ea eb
    rcases ea with ⟨rfl, rfl⟩; rcases eb with ⟨rfl, rfl⟩
    exact ⟨.imp fa fb, ⟨sa, sb⟩, by simp [mImpC, Formula.subst, Formula.code]⟩
  · obtain ⟨fa, rfl⟩ := mIsForm_nat ha
    exact ⟨.all x fa, Or.inl rfl, by simp [Formula.subst, mAllC, Formula.code]⟩
  · obtain ⟨fa, rfl, hfa⟩ := mNotFree_nat hnf
    exact ⟨.all y fa, Or.inr (Or.inl hfa),
      by simp [Formula.subst, hne, subst_not_free hfa, mAllC, Formula.code]⟩
  · obtain ⟨tu', htu', hny⟩ := mNotInT_nat hnt; cases term_code_injective htu'
    obtain ⟨fa, sa, ea⟩ := ih _ pa; simp only [mPair_nat, Nat.pair_eq_pair] at ea
    rcases ea with ⟨rfl, rfl⟩
    exact ⟨.all y fa, Or.inr (Or.inr ⟨hny, sa⟩), by simp [Formula.subst, hne, mAllC, Formula.code]⟩

lemma mAxiom_nat {g : ℕ} (h : mAxiom (M := ℕ) g) : ∃ φ : Formula, φ.code = g ∧ PAProves φ := by
  have h' := (mAxiom_iff g).mp h
  rcases h' with ⟨a, b, ha, hb, rfl⟩ | h'
  · obtain ⟨fa, rfl⟩ := mIsForm_nat ha; obtain ⟨fb, rfl⟩ := mIsForm_nat hb
    exact ⟨_, by simp [mImpC, Formula.code], .propK fa fb⟩
  rcases h' with ⟨a, b, c, ha, hb, hc, rfl⟩ | h'
  · obtain ⟨fa, rfl⟩ := mIsForm_nat ha; obtain ⟨fb, rfl⟩ := mIsForm_nat hb
    obtain ⟨fc, rfl⟩ := mIsForm_nat hc; exact ⟨_, by simp [mImpC, Formula.code], .propS fa fb fc⟩
  rcases h' with ⟨a, ha, rfl⟩ | h'
  · obtain ⟨fa, rfl⟩ := mIsForm_nat ha
    exact ⟨_, by simp [mImpC, mNegC, mBotC, Formula.neg, Formula.code], .dne fa⟩
  rcases h' with ⟨x, a, t, r, hs, rfl⟩ | h'
  · obtain ⟨fa, tt, rfl, rfl, hs', rfl⟩ := mSubstF_nat hs
    exact ⟨_, by simp [mImpC, mAllC, Formula.code], .allElim x fa tt hs'⟩
  rcases h' with ⟨x, a, b, ha, hb, rfl⟩ | h'
  · obtain ⟨fa, rfl⟩ := mIsForm_nat ha; obtain ⟨fb, rfl⟩ := mIsForm_nat hb
    exact ⟨_, by simp [mImpC, mAllC, Formula.code], .allImp x fa fb⟩
  rcases h' with ⟨x, a, hnf, rfl⟩ | h'
  · obtain ⟨fa, rfl, hnf'⟩ := mNotFree_nat hnf
    exact ⟨_, by simp [mImpC, mAllC, Formula.code], .allIntro x fa hnf'⟩
  rcases h' with ⟨t, ht, rfl⟩ | h'
  · obtain ⟨tt, rfl⟩ := mIsTerm_nat ht; exact ⟨_, by simp [mEqC, Formula.code], .eqRefl tt⟩
  rcases h' with ⟨x, a, t₁, t₂, r₁, r₂, s1, s2, rfl⟩ | h'
  · obtain ⟨fa₁, tt₁, rfl, rfl, hs₁, rfl⟩ := mSubstF_nat s1
    obtain ⟨fa₂, tt₂, e, rfl, hs₂, rfl⟩ := mSubstF_nat s2
    cases formula_code_injective e
    exact ⟨_, by simp [mImpC, mEqC, Formula.code], .eqSubst x fa₁ tt₁ tt₂ hs₁ hs₂⟩
  refine h'.elim (fun e => ⟨axSuccNeZero, (mOfNat_nat axSuccNeZero.code).symm.trans e.symm, .succNeZero⟩) fun h' =>
    h'.elim (fun e => ⟨axSuccInj, (mOfNat_nat axSuccInj.code).symm.trans e.symm, .succInj⟩) fun h' =>
    h'.elim (fun e => ⟨axAddZero, (mOfNat_nat axAddZero.code).symm.trans e.symm, .addZero⟩) fun h' =>
    h'.elim (fun e => ⟨axAddSucc, (mOfNat_nat axAddSucc.code).symm.trans e.symm, .addSucc⟩) fun h' =>
    h'.elim (fun e => ⟨axMulZero, (mOfNat_nat axMulZero.code).symm.trans e.symm, .mulZero⟩) fun h' =>
    h'.elim (fun e => ⟨axMulSucc, (mOfNat_nat axMulSucc.code).symm.trans e.symm, .mulSucc⟩) fun ⟨x, a, a0, as, s0, ss, eg⟩ => ?_
  obtain ⟨fa₁, tz, rfl, ez, _, rfl⟩ := mSubstF_nat s0
  obtain ⟨fa₂, ts, ef, es, _, rfl⟩ := mSubstF_nat ss
  cases formula_code_injective ef
  cases term_code_injective (show tz.code = Term.zero.code from ez)
  have hts : ts = .succ (.var x) :=
    term_code_injective (by simpa [mSuccC, mVarC, Term.code] using es)
  subst hts; exact ⟨_, by rw [eg]; simp [mImpC, mAllC, Formula.code], .induction x fa₁⟩

lemma mProv_nat_iff (φ : Formula) : mProv (M := ℕ) φ.code ↔ PAProves φ := by
  refine ⟨fun h => ?_, fun h => by simpa using m_prov_of_pa (M := ℕ) h⟩
  have hex : ∃ θ : Formula, θ.code = φ.code ∧ PAProves θ :=
    mTrace_nat_elim (Q := fun z => ∃ θ : Formula, θ.code = z ∧ PAProves θ) (fun z _ ih hs => by
      rcases hs with hax | ⟨a, pa, pab⟩ | ⟨x, a, pa, rfl⟩
      · exact mAxiom_nat hax
      · obtain ⟨fa, rfl, p1⟩ := ih a pa; obtain ⟨fab, e, p2⟩ := ih _ pab
        cases fab with
        | imp u w =>
          simp only [Formula.code, mImpC, mOfNat_nat, mPair_nat, Nat.pair_eq_pair] at e
          obtain ⟨eu, rfl⟩ := e.2; cases formula_code_injective eu
          exact ⟨w, rfl, .mp p2 p1⟩
        | bot | eq _ _ | all _ _ =>
          simp [Formula.code, mImpC, mPair_nat, Nat.pair_eq_pair] at e
      · obtain ⟨fa, rfl, p1⟩ := ih a pa; exact ⟨.all x fa, by simp [mAllC, Formula.code], .gen x p1⟩)
      ((mProv_iff φ.code).mp h)
  obtain ⟨θ, he, hp⟩ := hex; exact formula_code_injective he ▸ hp

/-! ### Hilbert-Bernays D1, D2, D3, Diagonal Lemma, Löb's theorem, and main theorem -/

def provF : Formula := sProv.toF 1
def provSent (ξ : Formula) : Formula := provF.subst 1 (numeral ξ.code)

lemma s1_unary_freeVars (base : ℕ) (s : S1 1) : (s.toF base).freeVars ⊆ {base} := fun z hz => by
  have := s.freeVars_toF base hz; exact Finset.mem_singleton.mpr (by omega)

lemma s1_binary_freeVars (s : S1 2) : (s.toF 0).freeVars ⊆ {0, 1} := fun z hz => by
  have := s.freeVars_toF 0 hz; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

lemma subst_closed_isSentence {α : Formula} {x n : ℕ} (hα : α.freeVars ⊆ {x}) :
    (α.subst x (numeral n)).IsSentence := by
  have hsub : ∀ (ψ : Formula), (ψ.subst x (numeral n)).freeVars ⊆ ψ.freeVars.erase x := by
    have ht : ∀ (t : Term), (t.subst x (numeral n)).vars ⊆ t.vars.erase x := fun t => by
      induction t with
      | var y =>
        by_cases h : y = x <;> simp [Term.subst, h, numeral_vars, Term.vars]
      | zero => simp [Term.subst, Term.vars]
      | succ _ ih => exact ih
      | add _ _ i1 i2 =>
        intro z hz; rcases Finset.mem_union.mp hz with m | m
        · have := Finset.mem_erase.mp (i1 m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_left _ this.2⟩
        · have := Finset.mem_erase.mp (i2 m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_right _ this.2⟩
      | mul _ _ i1 i2 =>
        intro z hz; rcases Finset.mem_union.mp hz with m | m
        · have := Finset.mem_erase.mp (i1 m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_left _ this.2⟩
        · have := Finset.mem_erase.mp (i2 m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_right _ this.2⟩
    intro ψ; induction ψ with
    | bot => simp [Formula.subst, Formula.freeVars]
    | eq a b =>
      intro z hz; rcases Finset.mem_union.mp hz with m | m
      · have := Finset.mem_erase.mp (ht a m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_left _ this.2⟩
      · have := Finset.mem_erase.mp (ht b m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_right _ this.2⟩
    | imp _ _ i1 i2 =>
      intro z hz; rcases Finset.mem_union.mp hz with m | m
      · have := Finset.mem_erase.mp (i1 m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_left _ this.2⟩
      · have := Finset.mem_erase.mp (i2 m); exact Finset.mem_erase.mpr ⟨this.1, Finset.mem_union_right _ this.2⟩
    | all y a ih =>
      by_cases h : y = x
      · subst h; simp [Formula.subst, Formula.freeVars]
      · intro z hz; simp only [Formula.subst, h, ↓reduceIte, Formula.freeVars, Finset.mem_erase] at hz ⊢
        have := Finset.mem_erase.mp (ih hz.2); exact ⟨this.1, hz.1, this.2⟩
  refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
  have := Finset.mem_erase.mp (hsub α hz)
  exact this.1 (Finset.mem_singleton.mp (hα this.2))

lemma provSent_isSentence (ξ : Formula) : (provSent ξ).IsSentence :=
  subst_closed_isSentence (s1_unary_freeVars 1 sProv)

lemma iff_isSentence {a b : Formula} (ha : a.IsSentence) (hb : b.IsSentence) :
    (a.iff b).IsSentence := by
  dsimp only [Formula.IsSentence] at ha hb ⊢
  simp [Formula.iff, Formula.and, Formula.neg, Formula.freeVars, ha, hb]

lemma imp_isSentence {a b : Formula} (ha : a.IsSentence) (hb : b.IsSentence) :
    (a.imp b).IsSentence := by
  dsimp only [Formula.IsSentence] at ha hb ⊢
  simp [Formula.freeVars, ha, hb]

lemma all_imp_isUnary {f1 f2 f3 : Formula} (h1 : f1.freeVars ⊆ {0, 1})
    (h2 : f2.freeVars ⊆ {1}) (h3 : f3.IsSentence) :
    (Formula.all 1 (f1.imp (f2.imp f3))).freeVars ⊆ {0} := fun z hz => by
  simp only [Formula.freeVars, Finset.mem_erase, Finset.mem_union] at hz
  rcases hz with ⟨hz1, m1 | m2 | m3⟩
  · have hm := h1 m1; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    exact Finset.mem_singleton.mpr (hm.resolve_right hz1)
  · exact (hz1 (Finset.mem_singleton.mp (h2 m2))).elim
  · rw [h3] at m3; exact nomatch m3

lemma iff_isUnary {φ F : Formula} (hφ : φ.IsSentence) (hF : F.freeVars ⊆ {0}) :
    (φ.iff F).IsUnaryFormula := fun z hz => by
  dsimp only [Formula.IsSentence] at hφ
  simp only [Formula.iff, Formula.and, Formula.neg, Formula.freeVars, Finset.union_empty,
    hφ, Finset.empty_union, Finset.union_self] at hz
  exact hF hz

lemma holds_all1_imp3 {M : Type} [PAModel M] (env : ℕ → M) (n : ℕ) (f1 f2 f3 : Formula) :
    Holds env ((Formula.all 1 (f1.imp (f2.imp f3))).subst 0 (numeral n)) ↔
      ∀ r : M, Holds (Function.update (Function.update env 0 (mOfNat n)) 1 r) f1 →
        Holds (Function.update (Function.update env 0 (mOfNat n)) 1 r) f2 →
        Holds (Function.update (Function.update env 0 (mOfNat n)) 1 r) f3 := by
  rw [Holds_subst env (substitutable_of_closed _ 0 (numeral_vars n)), evalT_numeral]; rfl

lemma holds_iff_subst0 {M : Type} [PAModel M] (env : ℕ → M) (n : ℕ) (φ F : Formula)
    (hφ : φ.IsSentence) :
    Holds env ((φ.iff F).subst 0 (numeral n)) ↔
      (Holds env φ ↔ Holds (Function.update env 0 (mOfNat n)) F) := by
  rw [Holds_subst env (substitutable_of_closed _ 0 (numeral_vars n)), Holds_iff, evalT_numeral]
  exact iff_congr (Holds_congr fun z hz => by rw [hφ] at hz; exact nomatch hz) Iff.rfl

@[simp] lemma holds_provSent {M : Type} [PAModel M] (env : ℕ → M) (ξ : Formula) :
    Holds env (provSent ξ) ↔ mProv (mOfNat ξ.code : M) := by
  dsimp only [provSent, provF]
  rw [Holds_subst env (substitutable_of_closed _ 1 (numeral_vars _)), sProv.holds_toF 1]
  simp only [mProv, evalT_numeral]
  exact Iff.of_eq (congrArg sProv.eval (funext fun i => by rw [Fin.eq_zero i]; simp))

lemma pa_D1 {ξ : Formula} (h : PAProves ξ) : PAProves (provSent ξ) :=
  pa_complete (provSent_isSentence ξ) fun _ _ env => (holds_provSent env ξ).mpr (m_prov_of_pa h)

lemma pa_D2 (ξ₁ ξ₂ : Formula) :
    PAProves ((provSent (ξ₁.imp ξ₂)).imp ((provSent ξ₁).imp (provSent ξ₂))) :=
  pa_complete (imp_isSentence (provSent_isSentence _)
    (imp_isSentence (provSent_isSentence _) (provSent_isSentence _))) fun _ _ env h1 h2 => by
    rw [holds_provSent] at h1 h2 ⊢; rw [← mImpC_ofNat] at h1; exact m_prov_mp h1 h2

lemma pa_D3 (ξ : Formula) : PAProves ((provSent ξ).imp (provSent (provSent ξ))) :=
  pa_complete (imp_isSentence (provSent_isSentence _) (provSent_isSentence _)) fun _ _ env h => by
    rw [holds_provSent] at h ⊢
    have hc := sProv.sigma1_complete 1 (fun _ => (mOfNat ξ.code : _)) h
    rwa [sProv.mCode_unary 1 ξ.code] at hc

/-- Diagonal lemma instance for Löb's theorem: `PA ⊢ ψ ↔ (Prov(⌜ψ⌝) → θ)`. -/
lemma diag_loeb_aux (S P θ : Formula) (hS : S.freeVars ⊆ {0, 1}) (hP : P.freeVars ⊆ {1})
    (hθ : θ.IsSentence)
    (hSs : ∀ {M : Type} [PAModel M] (env : ℕ → M) (α : Formula) (r : M),
      Holds (Function.update (Function.update env 0 (mOfNat α.code)) 1 r) S ↔
        r = mOfNat (α.subst 0 (numeral α.code)).code)
    (hPs : ∀ {M : Type} [PAModel M] (env : ℕ → M) (r : M),
      Holds (Function.update env 1 r) P ↔ mProv r) :
    ∃ ψ : Formula, ψ.IsSentence ∧ PAProves (ψ.iff ((provSent ψ).imp θ)) := by
  let α : Formula := .all 1 (S.imp (P.imp θ))
  let ψ : Formula := α.subst 0 (numeral α.code)
  have hψ : ψ.IsSentence := subst_closed_isSentence (all_imp_isUnary hS hP hθ)
  refine ⟨ψ, hψ, pa_complete (iff_isSentence hψ (imp_isSentence (provSent_isSentence ψ) hθ))
    fun M _ env => ?_⟩
  rw [Holds_iff]
  have hθ_u : ∀ r : M, Holds (Function.update (Function.update env 0 (mOfNat α.code)) 1 r) θ ↔
      Holds env θ := fun r => Holds_congr fun z hz => by rw [hθ] at hz; exact nomatch hz
  have h1 : Holds env ψ ↔ (mProv (mOfNat ψ.code : M) → Holds env θ) := by
    refine (holds_all1_imp3 env α.code S P θ).trans ?_
    simp only [hSs env α, hPs, hθ_u, forall_eq]; rfl
  exact h1.trans (imp_congr (holds_provSent env ψ).symm Iff.rfl)

lemma pa_diag_loeb {θ : Formula} (hθ : θ.IsSentence) :
    ∃ ψ : Formula, ψ.IsSentence ∧ PAProves (ψ.iff ((provSent ψ).imp θ)) :=
  diag_loeb_aux (sSubst0Num.toF 0) provF θ
    (s1_binary_freeVars sSubst0Num)
    (s1_unary_freeVars 1 sProv) hθ
    (fun _ α r => (sSubst0Num.holds_toF 0 _).trans ((Iff.of_eq (congrArg sSubst0Num.eval
      (funext fun i => by
        have := i.2
        by_cases h0 : i.1 = 0
        · simp [h0]
        · have h1 : i.1 = 1 := by omega
          simp [h1]))).trans (sSubst0Num_spec α r)))
    (fun _ r => (sProv.holds_toF 1 _).trans (Iff.of_eq (congrArg sProv.eval
      (funext fun i => by rw [Fin.eq_zero i]; simp))))

/-- Löb's theorem for first-order `PA`: if `PA ⊢ Prov(⌜θ⌝) → θ`, then `PA ⊢ θ`. -/
theorem pa_loeb {θ : Formula} (hθ : θ.IsSentence) (h : PAProves ((provSent θ).imp θ)) :
    PAProves θ := by
  obtain ⟨ψ, _, hdiag⟩ := pa_diag_loeb hθ
  have h1 : PAProves (ψ.imp ((provSent ψ).imp θ)) := pa_andE1 hdiag
  have h2 : PAProves ((provSent ψ).imp (provSent ((provSent ψ).imp θ))) :=
    .mp (pa_D2 ψ ((provSent ψ).imp θ)) (pa_D1 h1)
  have h3 : PAProves ((provSent ((provSent ψ).imp θ)).imp
      ((provSent (provSent ψ)).imp (provSent θ))) := pa_D2 (provSent ψ) θ
  have hd3 : PAProves ((provSent ψ).imp (provSent (provSent ψ))) := pa_D3 ψ
  have h5 : PAProves ((provSent ψ).imp θ) :=
    pa_complete (imp_isSentence (provSent_isSentence ψ) hθ) fun _ _ env hp =>
      pa_sound_model h env
        (pa_sound_model h3 env (pa_sound_model h2 env hp) (pa_sound_model hd3 env hp))
  exact .mp h5 (pa_D1 (.mp (pa_andE2 hdiag) h5))

lemma eval_sIffProv {M : Type} [PAModel M] (φ ψ : Formula) :
    (sIffProv φ.code).eval (fun _ => (mOfNat ψ.code : M)) ↔
      mProv (mOfNat (φ.iff ψ).code : M) := by
  simp +arith only [cast_eq, sIffProv, letImpC, letNegC, eval_letTag2, eval_sApp1_prov,
    TExpr.eval, tv, Fin.snoc, Fin.castLT_mk, ↓reduceDIte]
  exact Iff.of_eq (congrArg mProv (mIffC_ofNat (M := M) φ ψ))

lemma isr_of_prov_witness (φ F : Formula) (hφ : φ.IsSentence) (hF : F.freeVars ⊆ {0})
    (hF_spec : ∀ {M : Type} [PAModel M] (env : ℕ → M) (ψ : Formula),
      Holds (Function.update env 0 (mOfNat ψ.code)) F ↔ mProv (mOfNat (φ.iff ψ).code : M)) :
    IsIrreduciblySelfReferential φ := by
  have hχ : (φ.iff F).IsUnaryFormula := iff_isUnary hφ hF
  refine ⟨φ.iff F, hχ, fun ψ hψ => ?_⟩
  have hθ : (φ.iff ψ).IsSentence := iff_isSentence hφ hψ
  have hχψ : ((φ.iff F).subst 0 (numeral ψ.code)).IsSentence := subst_closed_isSentence hχ
  have hhold : ∀ {M : Type} [PAModel M] (env : ℕ → M),
      Holds env ((φ.iff F).subst 0 (numeral ψ.code)) ↔
        (Holds env φ ↔ mProv (mOfNat (φ.iff ψ).code : M)) :=
    fun env => (holds_iff_subst0 env ψ.code φ F hφ).trans (iff_congr Iff.rfl (hF_spec env ψ))
  have h12 : PAProves (φ.iff ψ) ↔ PAProves (ψ.iff ((φ.iff F).subst 0 (numeral ψ.code))) := by
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · have hB := pa_D1 h1
      refine pa_complete (iff_isSentence hψ hχψ) fun M _ env => ?_
      rw [Holds_iff, hhold]
      have e1 : Holds env φ ↔ Holds env ψ := (Holds_iff _ _ _).mp (pa_sound_model h1 env)
      have eB : mProv (mOfNat (φ.iff ψ).code : M) :=
        (holds_provSent env (φ.iff ψ)).mp (pa_sound_model hB env)
      exact ⟨fun hp => ⟨fun _ => eB, fun _ => e1.mpr hp⟩, fun hc => e1.mp (hc.mpr eB)⟩
    · refine pa_loeb hθ (pa_complete (imp_isSentence (provSent_isSentence _) hθ)
        fun M _ env hB => ?_)
      have eB : mProv (mOfNat (φ.iff ψ).code : M) := (holds_provSent env (φ.iff ψ)).mp hB
      have e2 : Holds env ψ ↔ (Holds env φ ↔ mProv (mOfNat (φ.iff ψ).code : M)) :=
        ((Holds_iff _ _ _).mp (pa_sound_model h2 env)).trans (hhold env)
      rw [Holds_iff]
      exact ⟨fun hp => e2.mpr ⟨fun _ => eB, fun _ => hp⟩, fun hq => (e2.mp hq).mpr eB⟩
  have h13 : PAProves (φ.iff ψ) ↔ PAProves (((φ.iff F).subst 0 (numeral ψ.code)).iff φ) := by
    refine ⟨fun h1 => ?_, fun h3 => ?_⟩
    · have hB := pa_D1 h1
      refine pa_complete (iff_isSentence hχψ hφ) fun M _ env => ?_
      rw [Holds_iff, hhold]
      have eB : mProv (mOfNat (φ.iff ψ).code : M) :=
        (holds_provSent env (φ.iff ψ)).mp (pa_sound_model hB env)
      exact ⟨fun hc => hc.mpr eB, fun hp => ⟨fun _ => eB, fun _ => hp⟩⟩
    · let env0 : ℕ → ℕ := fun _ => 0
      have hh0 : Holds env0 ((φ.iff F).subst 0 (numeral ψ.code)) ↔
          (Holds env0 φ ↔ mProv (M := ℕ) (φ.iff ψ).code) := by
        simpa only [mOfNat_nat] using hhold (M := ℕ) env0
      have e3 : (Holds env0 φ ↔ mProv (M := ℕ) (φ.iff ψ).code) ↔ Holds env0 φ :=
        hh0.symm.trans ((Holds_iff _ _ _).mp (pa_sound_model h3 env0))
      have hm : mProv (M := ℕ) (φ.iff ψ).code := by
        by_cases hp : Holds env0 φ
        · exact (e3.mpr hp).mp hp
        · by_contra hnm; exact hp (e3.mp ⟨fun h => (hp h).elim, fun h => (hnm h).elim⟩)
      exact (mProv_nat_iff (φ.iff ψ)).mp hm
  exact ⟨h12, h12.symm.trans h13⟩

/-- Main theorem (answering MathOverflow 417499): every sentence `φ` of first-order Peano
arithmetic `PA` is irreducibly self-referential over `PA`. -/
theorem main_proof : ∀ φ : Formula, φ.IsSentence → IsIrreduciblySelfReferential φ := fun φ hφ =>
  isr_of_prov_witness φ ((sIffProv φ.code).toF 0) hφ (s1_unary_freeVars 0 (sIffProv φ.code))
    fun _ ψ => ((sIffProv φ.code).holds_toF 0 _).trans
      ((Iff.of_eq (congrArg (sIffProv φ.code).eval
        (funext fun i => by rw [Fin.eq_zero i]; simp))).trans (eval_sIffProv φ ψ))

end MO417499

theorem OMA.solution : type_of% @OMA.S_mo_417499.main :=
  MO417499.main_proof
