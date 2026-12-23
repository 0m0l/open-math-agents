import OMAStatements.S_mo_376258

-- Credit: @jonradoff

/-!
The coefficients of the Euler product of a rational Weierstrass equation are computed by one TM2
machine. Scale the equation to integer coefficients (a_i times D^i, D the product of the
denominators). At a prime p, repeat the change of variables (p, r, s, t), r, s, t below p^6, as long
as the coefficients stay integral (at most |Delta| + 1 times). The result is minimal at p: an
integral model with a smaller discriminant would come from a change (u, r, s, t) with |u| < 1, whose
r, s, t are p-adic integers (Silverman VII.1.3(d), from the transformation rules of b6 and b8), and
r, s, t modulo p^6 then pass the search. Two minimal models differ by a change with u a unit and
r, s, t integral, so the reduction of Mathlib's minimal model over the p-adic integers has as many
affine points as the computed integer model modulo p, and it is singular exactly when p divides
the discriminant. With a_p = p - #affine points and the Hecke recursion at each prime power, the
coefficient of n is the product over the prime powers in n. The word function on the input bits
(parse, compute, write the answer) is primitive recursive, and the forward bridge from Mathlib's
Computable to TM2Computable gives the machine.

Parts of the machine library below are adapted from works licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0):
* the polynomial-time TM2 layer (section M0): Google DeepMind's formal-papers (PaperLib,
  https://github.com/google-deepmind/formal-papers, commit e40841e338ca701766205118b02a9f4339ceef94),
  modules Computability/Complexity/PolynomialTime/{Defs, Basic, Composition};
* restriction of a TM2 program to finitely many labels and the bundled machine of a code
  (sections M1 and M2): jiamo/lambda-computability (https://github.com/jiamo/lambda-computability,
  commit 5474f4f3), files Start/TM2Restrict.lean and Start/TM2Forward.lean;
* trNat_eq_ite, trNat_eq_map_bits, primrec_trNat and Nat.primrec_bits (section M2):
  cslib-community/cslib-frontier (https://github.com/cslib-community/cslib-frontier, commit 3edaa3eb),
  file CslibFrontier/Computability/Machines/Turing/TM2/PartrecToTM2.lean, Copyright (c) 2026
  Christian Reitwiessner, Matthew Doty.
Changes: ported to Lean v4.33.1 with the platform's Mathlib, flattened into one file, namespaces
renamed, private declarations made public, comments removed. The rest of the bridge (sections M3 to
M6) is from lean-computability (MIT License, (c) 2026 Metavert LLC); sections M7 to M18 are new.
-/


section M0

section PLM32

section

namespace Polynomial

theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

theorem eval_le_eval_comp_of_le (p q : Polynomial ℕ) {g : ℕ → ℕ}
    (hg : ∀ n, g n ≤ q.eval n) (n : ℕ) : p.eval (g n) ≤ (p.comp q).eval n := by
  rw [Polynomial.eval_comp]; exact p.monotone_eval_nat (hg n)

end Polynomial

namespace Turing

open Computability StateTransition

lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def pushBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.pushBound + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
  | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
  | .goto _ | .halt => 0

lemma pushBound_def {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (s : Stmt Γ Λ σ) :
    s.pushBound =
      match s with
      | .push _ _ q => q.pushBound + 1
      | .peek _ _ q | .pop _ _ q | .load _ q => q.pushBound
      | .branch _ q₁ q₂ => max q₁.pushBound q₂.pushBound
      | .goto _ | .halt => 0 := by cases s <;> rfl

@[simp]
lemma pushBound_push {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).pushBound = q.pushBound + 1 := by rfl

@[simp]
lemma pushBound_peek {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_pop {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_load {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).pushBound = q.pushBound := by rfl

@[simp]
lemma pushBound_branch {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).pushBound = max q₁.pushBound q₂.pushBound := by rfl

@[simp]
lemma pushBound_goto {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (l : σ → Λ) :
    (Stmt.goto (Γ := Γ) l).pushBound = 0 := by rfl

@[simp]
lemma pushBound_halt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    (Stmt.halt : Stmt Γ Λ σ).pushBound = 0 := by rfl

theorem length_stepAux_stk_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.pushBound := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, pushBound_push]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, pushBound_peek] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, pushBound_pop]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, pushBound_load] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, pushBound_branch]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def stepPushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound

lemma stepPushBound_def (tm : FinTM2) :
    tm.stepPushBound = (let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).pushBound) := by rfl

theorem pushBound_le_stepPushBound (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).pushBound ≤ tm.stepPushBound := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').pushBound) (Finset.mem_univ l)

theorem length_step_stk_le (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.stepPushBound := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.length_stepAux_stk_le (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.pushBound_le_stepPushBound l) _)

theorem length_iterate_step_stk_le (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.stepPushBound := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, iterate_bind_none] at h; cases h
    · rw [iterate_bind_some_step tm.step t hstep] at h
      have h₁ := tm.length_step_stk_le hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

lemma length_initList_stk_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.stepPushBound := by
  have hiter := tm.length_iterate_step_stk_le h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (length_initList_stk_le tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

def TM2ComputableInTime.mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInTime ea eb f) {T : ℕ → ℕ}
    (hT : ∀ n, h.time n ≤ T n) : TM2ComputableInTime ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  time := T
  outputsFun a := (h.outputsFun a).mono (hT (ea a).length)

noncomputable def TM2ComputableInPolyTime.outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time

lemma TM2ComputableInPolyTime.outputBoundPoly_def {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) :
    h.outputBoundPoly = Polynomial.X + Polynomial.C h.tm.stepPushBound * h.time := by rfl

@[simp]
lemma TM2ComputableInPolyTime.eval_outputBoundPoly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.outputBoundPoly.eval n = n + h.tm.stepPushBound * h.time.eval n := by simp [outputBoundPoly]

theorem TM2ComputableInPolyTime.length_output_le {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.outputBoundPoly.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [eval_outputBoundPoly, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma encodeProdList_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    encodeProdList ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp]
lemma encodeProdList_apply {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    encodeProdList ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp]
lemma length_encodeProdList {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (encodeProdList ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [encodeProdList]

@[simp]
lemma encodingProd_encode_eq_encodeProdList {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = encodeProdList ea.encode eb.encode := by rfl

def ComputableInTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (T : ℕ → ℕ) (f : α → β) : Prop :=
  ∃ h : TM2ComputableInTime ea eb f, ∀ n, h.time n ≤ T n

lemma computableInTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (T : ℕ → ℕ) (f : α → β) :
    ComputableInTime ea eb T f = (∃ h : TM2ComputableInTime ea eb f, ∀ n, h.time n ≤ T n) := by rfl

@[simp]
lemma computableInTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {T : ℕ → ℕ} {f : α → β} :
    ComputableInTime ea eb T f ↔ ∃ h : TM2ComputableInTime ea eb f, ∀ n, h.time n ≤ T n := Iff.rfl

theorem computableInTime_iff_exists_time_eq {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {T : ℕ → ℕ} {f : α → β} :
    ComputableInTime ea eb T f ↔ ∃ h : TM2ComputableInTime ea eb f, h.time = T :=
  ⟨fun ⟨h, hT⟩ ↦ ⟨h.mono hT, rfl⟩, fun ⟨h, hEq⟩ ↦ ⟨h, fun n ↦ by rw [hEq]⟩⟩

theorem ComputableInTime.mono {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {T₁ T₂ : ℕ → ℕ} {f : α → β} (h : ComputableInTime ea eb T₁ f) (hT : ∀ n, T₁ n ≤ T₂ n) :
    ComputableInTime ea eb T₂ f :=
  let ⟨M, hM⟩ := h; ⟨M, fun n ↦ (hM n).trans (hT n)⟩

def ComputableInPolyTime {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

lemma computableInPolyTime_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) :
    ComputableInPolyTime ea eb f = Nonempty (TM2ComputableInPolyTime ea eb f) := by rfl

@[simp]
lemma computableInPolyTime_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    ComputableInPolyTime ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem computableInPolyTime_iff_exists_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} :
    ComputableInPolyTime ea eb f ↔
      ∃ p : Polynomial ℕ, ComputableInTime ea eb (fun n ↦ p.eval n) f :=
  ⟨fun ⟨h⟩ ↦ ⟨h.time, h.toTM2ComputableInTime, fun _ ↦ le_rfl⟩,
   fun ⟨p, h, hp⟩ ↦ ⟨⟨h.toTM2ComputableAux, p, fun a ↦ (h.outputsFun a).mono (hp _)⟩⟩⟩

theorem ComputableInPolyTime.exists_output_length_poly {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.outputBoundPoly, h.length_output_le⟩

end Computability

end

end PLM32

section PLM33

section

namespace Turing

open Computability StateTransition

noncomputable def sampleOpt (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma sampleOpt_isSome {α : Type} (x : α) : (sampleOpt α).isSome := by
  classical simp [sampleOpt, show Nonempty α from ⟨x⟩]

def pushRevListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (pushRevListStmt k xs q)

lemma stepAux_pushRevListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushRevListStmt k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [pushRevListStmt]
  | cons x xs ih =>
    simp only [pushRevListStmt, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev constΓ (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def constProg (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (constΓ αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => pushRevListStmt true (w₀.reverse : List (constΓ αΓ βΓ true)) .halt

def constCfg (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (constΓ αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def constComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := constΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := constProg αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some false) u [])) =
          some (constCfg αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine exists_iterate_step ?_ ih
        exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (constProg αΓ βΓ w₀)))^[s]
          (some (constCfg αΓ βΓ (some true) [] [])) =
          some (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, constProg, constCfg]
      rw [stepAux_pushRevListStmt, List.reverse_reverse]
      exact congrArg some (cfg_ext rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (outputsInTimeOfExists false true (constΓ αΓ βΓ) Bool false Bool false
        (constProg αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (constCfg αΓ βΓ (some false) L [])
        (constCfg αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (exists_iterate_trans (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

@[simp]
lemma constComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (constComputableInPolyTime ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

def liftStmt {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (liftStmt injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (liftStmt injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (liftStmt injK injΛ onHalt getσ setσ q₁) (liftStmt injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def liftCfg {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma stepAux_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (liftStmt injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [liftStmt, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [liftStmt, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [liftStmt, TM2.stepAux, liftCfg, hget]
  | halt => cases onHalt <;> rfl

lemma iterate_liftStmt {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = liftStmt injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (liftCfg injK injΛ onHalt mkσ mkStk c)) =
      some (liftCfg injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [iterate_bind_none] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [iterate_bind_some_step _ t hstep₀] at ht
      have hstep : TM2.step M' (liftCfg injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (liftCfg injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, stepAux_liftStmt injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [iterate_bind_some_step _ t hstep]; exact ih ht

def transferStmt {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

lemma exists_iterate_transferStmt {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = transferStmt kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (cfg_ext rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine exists_iterate_step ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [transferStmt, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (cfg_ext rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

abbrev filterMapΓ (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def filterMapProg (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch Option.isSome
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => transferStmt 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def filterMapCfg (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def filterMapListComputableInPolyTime (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := filterMapΓ αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := filterMapProg αΓ βΓ (sampleOpt βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := sampleOpt βΓ
    let prog := filterMapProg αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) L [] [])) =
          some (filterMapCfg αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := sampleOpt_isSome b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u [] [])) =
              some (filterMapCfg αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine exists_iterate_step ?_ ih
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (filterMapCfg αΓ βΓ (some false) u acc [])) =
              some (filterMapCfg αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, filterMapProg, hb, TM2.stepAux, filterMapCfg, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine exists_iterate_step ?_ (ih acc)
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine exists_iterate_step ?_ (ih (b :: acc))
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, filterMapProg]
              rw [hb]
              dsimp only [TM2.stepAux, filterMapCfg, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (filterMapΓ αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : filterMapCfg αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := exists_iterate_transferStmt prog 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt sampleOpt_isSome rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (filterMapΓ αΓ βΓ) Bool (Option (Option βΓ))) =
            filterMapCfg αΓ βΓ none [] [] (L.filterMap p) :=
          cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases exists_iterate_trans h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (filterMapΓ αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@outputsInTimeOfExists (Fin 3) _ _ 0 2 (filterMapΓ αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none prog (L : List (filterMapΓ αΓ βΓ 0))
        (L.filterMap p : List (filterMapΓ αΓ βΓ 2)) (2 * L.length + 2)
        (filterMapCfg αΓ βΓ (some false) L [] [])
        (filterMapCfg αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp]
lemma filterMapListComputableInPolyTime_time (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (filterMapListComputableInPolyTime αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def fstComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma fstComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (fstComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def sndComputableInPolyTime {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  let M := filterMapListComputableInPolyTime (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (encodeProdList ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [encodeProdList_def, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (encodeProdList ea eb p) }

@[simp]
lemma sndComputableInPolyTime_time {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (sndComputableInPolyTime ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

theorem computableInPolyTime_id {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem computableInPolyTime_const {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨constComputableInPolyTime ea eb b₀⟩

theorem computableInPolyTime_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨fstComputableInPolyTime ea eb⟩

theorem computableInPolyTime_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨sndComputableInPolyTime ea eb⟩

end Computability

end

end PLM33

section PLM34

section

namespace Turing

open Computability StateTransition

abbrev CompK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev CompΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev compΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    CompK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := CompK h₁.tm.K h₂.tm.K
  let Γ' := compΓ h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := CompΛ h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (sampleOpt βΓ)
    | .inr true =>
      transferStmt (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.outputBoundPoly
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ h₁.time.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    cfg_ext rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [liftCfg, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (sampleOpt βΓ) sampleOpt_isSome rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := exists_iterate_transferStmt prog (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    sampleOpt_isSome rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    cfg_ext rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [liftCfg, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (liftCfg injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases exists_iterate_trans (exists_iterate_trans (exists_iterate_trans hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.length_output_le a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact h₂.time.monotone_eval_nat hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (liftCfg injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (liftCfg injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [liftCfg, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [liftCfg, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [liftCfg, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [liftCfg, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev ProdK (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev ProdΛ (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev prodΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : ProdK K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev ProdScratch (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := ProdK h₁.tm.K h₂.tm.K
  let Γ' := prodΓ h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := ProdΛ h₁.tm.Λ h₂.tm.Λ
  let Scratch := ProdScratch αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match sampleOpt αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      transferStmt (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      liftStmt injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      transferStmt (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (sampleOpt βΓ)
    | .inr 3 =>
      transferStmt (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      liftStmt injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      transferStmt (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (sampleOpt γΓ)
    | .inr 5 =>
      transferStmt (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ))
    | .inr 6 =>
      transferStmt (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (sampleOpt (βΓ ⊕ γΓ))
  let B₁ := h₁.outputBoundPoly
  let B₂ := h₂.outputBoundPoly
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
      Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ), time := pTime
      outputsFun := fun a ↦ ?_ }
  let L := ea a
  let y₁ := eb (f₁ a)
  let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun
  let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun
  let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : List.map (Equiv.refl αΓ).invFun (ea a) = L := List.map_id L
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (encodeProdList eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [encodeProdList_apply]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : sampleOpt αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, ha, TM2.stepAux]
        exact congrArg some (cfg_ext rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := sampleOpt_isSome x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine exists_iterate_step ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (cfg_ext rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := by
    funext j; rcases j with ((k | _) | j)
    · by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [base₂, emptyStk, injK₁, *]
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := exists_iterate_transferStmt prog (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (sampleOpt (h₁.tm.Γ h₁.tm.k₀)) sampleOpt_isSome rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [liftCfg, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, iterate_liftStmt injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : liftCfg injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (liftCfg injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [liftCfg, mkStk₁, halt₁, haltList, base₂, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 3 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [injK₁]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := injK₁ h₁.tm.k₁)
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 2 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := exists_iterate_transferStmt prog (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (sampleOpt βΓ) sampleOpt_isSome rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hy₁_eq] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | j)
    · by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := exists_iterate_transferStmt prog (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (sampleOpt (h₂.tm.Γ h₂.tm.k₀)) sampleOpt_isSome rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      liftCfg injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [liftCfg, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, iterate_liftStmt injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | j)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : liftCfg injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine cfg_ext rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (liftCfg injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [liftCfg, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 4 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [injK₂]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := injK₂ h₂.tm.k₁)
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 3 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := exists_iterate_transferStmt prog (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (sampleOpt γΓ) sampleOpt_isSome rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← List.map_reverse]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := by
    funext j; rcases j with ((_ | k) | j)
    · rfl
    · by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := exists_iterate_transferStmt prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := exists_iterate_transferStmt prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (sampleOpt (βΓ ⊕ γΓ)) sampleOpt_isSome rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases exists_iterate_trans
      (exists_iterate_trans
        (exists_iterate_trans
          (exists_iterate_trans
            (exists_iterate_trans
              (exists_iterate_trans
                (exists_iterate_trans (exists_iterate_trans hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.length_output_le a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.length_output_le a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  refine @outputsInTimeOfExists K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ prog
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (pTime.eval L.length)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

end Turing

namespace Computability

open Turing

theorem ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : ComputableInPolyTime ea eb f₁) (hf₂ : ComputableInPolyTime ea ec f₂) :
    ComputableInPolyTime ea (encodeProdList eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ
  let _ := Fintype.ofFinite γΓ
  let ⟨M₁⟩ := hf₁; let ⟨M₂⟩ := hf₂; exact ⟨M₁.prodMk M₂⟩

end Computability

end

end PLM34

end M0

section M1

namespace Turing

namespace Bridge

section Restrict

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type} [DecidableEq Λ] {σ : Type}

def restrictStmt (S : Finset Λ) (q₀ : {x // x ∈ S}) :
    TM2.Stmt Γ Λ σ → TM2.Stmt Γ {x // x ∈ S} σ
  | .push k f q => .push k f (restrictStmt S q₀ q)
  | .peek k f q => .peek k f (restrictStmt S q₀ q)
  | .pop k f q => .pop k f (restrictStmt S q₀ q)
  | .load a q => .load a (restrictStmt S q₀ q)
  | .branch p q₁ q₂ => .branch p (restrictStmt S q₀ q₁) (restrictStmt S q₀ q₂)
  | .goto l => .goto fun v => if h : l v ∈ S then ⟨l v, h⟩ else q₀
  | .halt => .halt

def restrict (S : Finset Λ) (q₀ : {x // x ∈ S}) (M : Λ → TM2.Stmt Γ Λ σ) :
    {x // x ∈ S} → TM2.Stmt Γ {x // x ∈ S} σ :=
  fun q => restrictStmt S q₀ (M q)

def mapCfg (S : Finset Λ) (c : TM2.Cfg Γ {x // x ∈ S} σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l.map Subtype.val, c.var, c.stk⟩

omit [DecidableEq K] [DecidableEq Λ] in
theorem mapCfg_injective (S : Finset Λ) :
    Function.Injective (mapCfg (Γ := Γ) (σ := σ) S) := by
  rintro ⟨l₁, v₁, T₁⟩ ⟨l₂, v₂, T₂⟩ h
  simp only [mapCfg, TM2.Cfg.mk.injEq] at h
  obtain ⟨hl, hv, hT⟩ := h
  have hl' : l₁ = l₂ := Option.map_injective Subtype.val_injective hl
  subst hl'; subst hv; subst hT
  rfl

theorem mapCfg_stepAux (S : Finset Λ) (q₀ : {x // x ∈ S}) :
    ∀ (q : TM2.Stmt Γ Λ σ), TM2.SupportsStmt S q →
      ∀ (v : σ) (T : ∀ k, List (Γ k)),
        mapCfg S (TM2.stepAux (restrictStmt S q₀ q) v T) = TM2.stepAux q v T := by
  intro q
  induction q with
  | push k f q ih => intro hq v T; exact ih hq _ _
  | peek k f q ih => intro hq v T; exact ih hq _ _
  | pop k f q ih => intro hq v T; exact ih hq _ _
  | load a q ih => intro hq v T; exact ih hq _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
      intro hq v T
      simp only [restrictStmt, TM2.stepAux]
      cases hp : p v
      · simpa using ih₂ hq.2 v T
      · simpa using ih₁ hq.1 v T
  | goto l =>
      intro hq v T
      simp only [restrictStmt, TM2.stepAux, mapCfg, Option.map_some]
      rw [dif_pos (hq v)]
  | halt => intro _ v T; rfl

theorem mapCfg_step (S : Finset Λ) (q₀ : {x // x ∈ S}) (M : Λ → TM2.Stmt Γ Λ σ)
    (hM : ∀ q ∈ S, TM2.SupportsStmt S (M q)) (c : TM2.Cfg Γ {x // x ∈ S} σ) :
    (TM2.step (restrict S q₀ M) c).map (mapCfg S) = TM2.step M (mapCfg S c) := by
  obtain ⟨l, v, T⟩ := c
  cases l with
  | none => rfl
  | some q =>
      simp only [mapCfg, Option.map_some, TM2.step, restrict]
      exact congrArg some (mapCfg_stepAux S q₀ (M q) (hM q q.2) v T)

theorem mapCfg_bind_step (S : Finset Λ) (q₀ : {x // x ∈ S}) (M : Λ → TM2.Stmt Γ Λ σ)
    (hM : ∀ q ∈ S, TM2.SupportsStmt S (M q)) (o : Option (TM2.Cfg Γ {x // x ∈ S} σ)) :
    (flip Bind.bind (TM2.step (restrict S q₀ M)) o).map (mapCfg S) =
      flip Bind.bind (TM2.step M) (o.map (mapCfg S)) := by
  cases o with
  | none => rfl
  | some c => exact mapCfg_step S q₀ M hM c

theorem iterate_map_opt (S : Finset Λ) (q₀ : {x // x ∈ S}) (M : Λ → TM2.Stmt Γ Λ σ)
    (hM : ∀ q ∈ S, TM2.SupportsStmt S (M q)) :
    ∀ (t : ℕ) (o : Option (TM2.Cfg Γ {x // x ∈ S} σ)),
      ((flip Bind.bind (TM2.step (restrict S q₀ M)))^[t] o).map (mapCfg S) =
        (flip Bind.bind (TM2.step M))^[t] (o.map (mapCfg S)) := by
  intro t
  induction t with
  | zero => intro o; rfl
  | succ t ih =>
      intro o
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
        mapCfg_bind_step S q₀ M hM]

end Restrict

end Bridge

end Turing

end M1

section M2

noncomputable abbrev Primcodable.ofFintypeEquiv (α : Type*) [Fintype α] : Primcodable α :=
  Primcodable.ofEquiv (Fin (Fintype.card α)) (Fintype.equivFin α)

namespace Turing

namespace Bridge

open StateTransition

theorem exists_iterate_of_reaches {α : Type} {f : α → Option α} {a b : α}
    (h : StateTransition.Reaches f a b) : ∃ t : ℕ, (flip Bind.bind f)^[t] (some a) = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, by rw [Function.iterate_succ_apply', ht]; exact hstep⟩

theorem reaches_of_iterate {α : Type} {f : α → Option α} :
    ∀ (t : ℕ) {a b : α}, (flip Bind.bind f)^[t] (some a) = some b →
      StateTransition.Reaches f a b := by
  intro t
  induction t with
  | zero => intro a b h; rw [Option.some_inj.1 h]; exact Relation.ReflTransGen.refl
  | succ t ih =>
      intro a b h
      rw [Function.iterate_succ_apply'] at h
      cases hx : (flip Bind.bind f)^[t] (some a) with
      | none => rw [hx] at h; exact absurd h (by simp [flip])
      | some c =>
          rw [hx] at h
          exact Relation.ReflTransGen.tail (ih hx) h

theorem part_eq_map_of_map_eq_map {α β γ : Type} {p : Part α} {q : Part β} {g : α → γ}
    {h : β → γ} {H : β → α} (hg : Function.Injective g) (hH : ∀ b, g (H b) = h b)
    (e : p.map g = q.map h) : p = q.map H := by
  ext x
  constructor
  · intro hx
    have hx' : g x ∈ q.map h := e ▸ Part.mem_map g hx
    obtain ⟨b, hb, hbx⟩ := (Part.mem_map_iff _).1 hx'
    exact (Part.mem_map_iff _).2 ⟨b, hb, hg ((hH b).trans hbx)⟩
  · intro hx
    obtain ⟨b, hb, rfl⟩ := (Part.mem_map_iff _).1 hx
    have hb' : h b ∈ p.map g := e.symm ▸ Part.mem_map h hb
    obtain ⟨y, hy, hyb⟩ := (Part.mem_map_iff _).1 hb'
    rwa [hg (hyb.trans (hH b).symm)] at hy

end Bridge

namespace PartrecToTM2

open ToPartrec StateTransition Bridge

instance fintypeK' : Fintype K' :=
  ⟨{K'.main, K'.rev, K'.aux, K'.stack}, fun x => by cases x <;> decide⟩

section Code

variable (c : Code)

def codeLabels : Finset Λ' := codeSupp c Cont'.halt

theorem trNormal_mem_codeLabels : trNormal c Cont'.halt ∈ codeLabels c :=
  codeSupp_self c Cont'.halt (trStmts₁_self _)

def mainLabel : {x // x ∈ codeLabels c} :=
  ⟨trNormal c Cont'.halt, trNormal_mem_codeLabels c⟩

theorem supportsStmt_tr (q : Λ') (hq : q ∈ codeLabels c) :
    TM2.SupportsStmt (codeLabels c) (tr q) :=
  (tr_supports c Cont'.halt).2 q hq

abbrev finTM2 : FinTM2 where
  K := K'
  k₀ := K'.main
  k₁ := K'.main
  Γ := fun _ => Γ'
  Λ := {x // x ∈ codeLabels c}
  main := mainLabel c
  σ := Option Γ'
  initialState := none
  m := restrict (codeLabels c) (mainLabel c) tr

theorem initList_stk (L : List Γ') : (initList (finTM2 c) L).stk = K'.elim L [] [] [] := by
  funext k
  cases k <;> rfl

theorem haltList_stk (L : List Γ') : (haltList (finTM2 c) L).stk = K'.elim L [] [] [] := by
  funext k
  cases k <;> rfl

theorem mapCfg_initList (v : List ℕ) :
    mapCfg (codeLabels c) (initList (finTM2 c) (trList v)) = init c v := by
  simp only [mapCfg, initList_stk, init]
  rfl

theorem mapCfg_haltList (w : List ℕ) :
    mapCfg (codeLabels c) (haltList (finTM2 c) (trList w)) = halt w := by
  simp only [mapCfg, haltList_stk, halt]
  rfl

theorem exists_steps_finTM2 {v w : List ℕ} (h : w ∈ Code.eval c v) :
    ∃ t : ℕ, (flip Bind.bind (finTM2 c).step)^[t]
      (some (initList (finTM2 c) (trList v))) = some (haltList (finTM2 c) (trList w)) := by
  have hmem : halt w ∈ StateTransition.eval (TM2.step tr) (init c v) := by
    rw [tr_eval c v]
    exact Part.mem_map _ h
  obtain ⟨hreach, -⟩ := StateTransition.mem_eval.1 hmem
  obtain ⟨t, ht⟩ := exists_iterate_of_reaches hreach
  refine ⟨t, ?_⟩
  change (flip Bind.bind (TM2.step (finTM2 c).m))^[t]
      (some (initList (finTM2 c) (trList v))) = some (haltList (finTM2 c) (trList w))
  have hmap : ((flip Bind.bind (TM2.step (restrict (codeLabels c) (mainLabel c) tr)))^[t]
      (some (initList (finTM2 c) (trList v)))).map (mapCfg (codeLabels c)) = some (halt w) := by
    rw [← ht, ← mapCfg_initList c v]
    exact iterate_map_opt (codeLabels c) (mainLabel c) tr (supportsStmt_tr c) t _
  rw [show (finTM2 c).m = restrict (codeLabels c) (mainLabel c) tr from rfl]
  have hval : ((flip Bind.bind (TM2.step (restrict (codeLabels c) (mainLabel c) tr)))^[t]
      (some (initList (finTM2 c) (trList v)))).map (mapCfg (codeLabels c)) =
      some (mapCfg (codeLabels c) (haltList (finTM2 c) (trList w))) :=
    hmap.trans (congrArg some (mapCfg_haltList c w).symm)
  obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.1 hval
  exact hy.trans (congrArg some (mapCfg_injective _ hy'))

noncomputable def finTM2_outputs {v w : List ℕ} (h : w ∈ Code.eval c v) :
    TM2Outputs (finTM2 c) (trList v) (some (trList w)) :=
  ⟨(exists_steps_finTM2 c h).choose, (exists_steps_finTM2 c h).choose_spec⟩

theorem finTM2_eval (v : List ℕ) :
    eval (finTM2 c).step (initList (finTM2 c) (trList v)) =
      (c.eval v).map fun w => haltList (finTM2 c) (trList w) := by
  have hresp : Respects (TM2.step (restrict (codeLabels c) (mainLabel c) tr)) (TM2.step tr)
      (fun a b => mapCfg (codeLabels c) a = b) :=
    fun_respects.2 fun a => by
      have h := mapCfg_step (codeLabels c) (mainLabel c) tr (supportsStmt_tr c) a
      rcases ha : TM2.step (restrict (codeLabels c) (mainLabel c) tr) a with _ | b <;>
        rw [ha] at h
      · exact h.symm
      · exact Relation.TransGen.single h.symm
  have h1 : eval (TM2.step tr) (init c v) = mapCfg (codeLabels c) <$>
      eval (TM2.step (restrict (codeLabels c) (mainLabel c) tr))
        (initList (finTM2 c) (trList v)) := by
    rw [← mapCfg_initList c v]
    exact tr_eval' _ _ (mapCfg (codeLabels c)) hresp _
  rw [PartrecToTM2.tr_eval] at h1
  simp only [Part.map_eq_map] at h1
  exact part_eq_map_of_map_eq_map (mapCfg_injective _) (fun w => mapCfg_haltList c w) h1.symm

end Code

theorem trNat_eq_ite (n : ℕ) :
    trNat n = if n = 0 then [] else (if n.bodd then Γ'.bit1 else Γ'.bit0) :: trNat n.div2 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn]
    have hnum : trNat n = trNum (Num.bit n.bodd (Num.ofNat' n.div2)) := by
      conv_lhs => rw [← Nat.bit_bodd_div2 n]
      rw [trNat, ← Num.ofNat'_eq, Num.ofNat'_bit]
      cases n.bodd <;> rfl
    rw [hnum, trNat, ← Num.ofNat'_eq]
    cases hb : n.bodd
    · rcases h : Num.ofNat' n.div2 with _ | p
      · have hd : n.div2 = 0 := by rw [← Num.to_of_nat n.div2, ← Num.ofNat'_eq, h]; rfl
        exact absurd (by rw [← Nat.bit_bodd_div2 n, hb, hd]; rfl) hn
      · rfl
    · cases Num.ofNat' n.div2 <;> rfl

theorem trNat_eq_map_bits (n : ℕ) :
    trNat n = n.bits.map fun b => if b then Γ'.bit1 else Γ'.bit0 := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h0 : b = false ∧ n = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp
    · have hne : Nat.bit b n ≠ 0 := by
        cases b <;> simp_all [Nat.bit]
      rw [trNat_eq_ite, if_neg hne, Nat.bodd_bit, Nat.div2_bit,
        Nat.bits_append_bit n b (by cases b <;> simp_all), List.map_cons, ih]

noncomputable instance primcodableΓ' : Primcodable Γ' :=
  Primcodable.ofFintypeEquiv Γ'

theorem primrec_trNat : Primrec trNat := by
  have hdig : Primrec fun b : Bool => if b then Γ'.bit1 else Γ'.bit0 := Primrec.dom_finite _
  have hl : Primrec fun p : Unit × List (List Γ') => p.2 := Primrec.snd
  have hlen : Primrec fun p : Unit × List (List Γ') => p.2.length := Primrec.list_length.comp hl
  have hget : Primrec fun p : Unit × List (List Γ') => p.2[p.2.length.div2]? :=
    Primrec.list_getElem?.comp hl (Primrec.nat_div2.comp hlen)
  have hcons : Primrec₂ fun (p : Unit × List (List Γ')) (t : List Γ') =>
      (if p.2.length.bodd then Γ'.bit1 else Γ'.bit0) :: t :=
    Primrec.list_cons.comp₂ (hdig.comp (Primrec.nat_bodd.comp (hlen.comp Primrec.fst))).to₂
      Primrec₂.right
  have hg : Primrec₂ fun (_ : Unit) (l : List (List Γ')) =>
      some (((l[l.length.div2]?).map fun t =>
        (if l.length.bodd then Γ'.bit1 else Γ'.bit0) :: t).getD []) :=
    (Primrec.option_some.comp (Primrec.option_getD.comp (Primrec.option_map hget hcons)
      (Primrec.const ([] : List Γ')))).to₂
  have := Primrec.nat_strong_rec (fun (_ : Unit) n => trNat n) hg fun _ n => by
    rw [show (List.range n).map (fun m => trNat m) = (List.range n).map trNat from rfl,
      List.length_map, List.length_range]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · have hlt : n.div2 < n := by rw [Nat.div2_val]; omega
      rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.map_some,
        Option.getD_some, trNat_eq_ite n, if_neg hn.ne']
  exact (this.comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

end PartrecToTM2

end Turing

open Turing.PartrecToTM2 in

theorem Nat.primrec_bits : Primrec Nat.bits :=
  (Primrec.list_map primrec_trNat
    ((Primrec.dom_finite fun x : Γ' => x == Γ'.bit1).comp Primrec.snd).to₂).of_eq fun n => by
    rw [trNat_eq_map_bits, List.map_map]
    exact (List.map_congr_left fun b _ => by cases b <;> rfl).trans (List.map_id _)

end M2

section M3

namespace Turing

open StateTransition

structure TM2PartComputable {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (f : α →. β)
    extends TM2ComputableAux αΓ βΓ where

  evals : ∀ a, eval tm.step (initList tm ((ea a).map inputAlphabet.invFun)) =
    (f a).map fun b => haltList tm ((eb b).map outputAlphabet.invFun)

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

namespace TM2PartComputable

noncomputable def toTM2Computable {f : α → β} (h : TM2PartComputable ea eb fun a => Part.some (f a)) :
    TM2Computable ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  outputsFun a := by
    have hmem : haltList h.tm ((eb (f a)).map h.outputAlphabet.invFun) ∈
        eval h.tm.step (initList h.tm ((ea a).map h.inputAlphabet.invFun)) := by
      rw [h.evals a]
      exact Part.mem_map _ (Part.mem_some _)
    have hreach := (mem_eval.1 hmem).1
    exact ⟨(Bridge.exists_iterate_of_reaches hreach).choose,
      (Bridge.exists_iterate_of_reaches hreach).choose_spec⟩

theorem dom_iff {f : α →. β} (h : TM2PartComputable ea eb f) (a : α) :
    (eval h.tm.step (initList h.tm ((ea a).map h.inputAlphabet.invFun))).Dom ↔ (f a).Dom := by
  rw [h.evals a]
  rfl

def ofList {f : α →. β} {g : List αΓ →. List βΓ} (h : TM2PartComputable id id g)
    (hg : ∀ a, g (ea a) = (f a).map eb) : TM2PartComputable ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  evals a := by
    refine (h.evals (ea a)).trans ?_
    rw [hg a, Part.map_map]
    rfl

end TM2PartComputable

namespace TM2Computable

def toTM2PartComputable {f : α → β} (h : TM2Computable ea eb f) :
    TM2PartComputable ea eb fun a => Part.some (f a) where
  toTM2ComputableAux := h.toTM2ComputableAux
  evals a := by
    have hreach : Reaches h.tm.step (initList h.tm ((ea a).map h.inputAlphabet.invFun))
        (haltList h.tm ((eb (f a)).map h.outputAlphabet.invFun)) :=
      Bridge.reaches_of_iterate (h.outputsFun a).steps (h.outputsFun a).evals_in_steps
    have hmem : haltList h.tm ((eb (f a)).map h.outputAlphabet.invFun) ∈
        eval h.tm.step (initList h.tm ((ea a).map h.inputAlphabet.invFun)) :=
      mem_eval.2 ⟨hreach, rfl⟩
    rw [Part.eq_some_iff.2 hmem, Part.map_some]

def ofList {f : α → β} {g : List αΓ → List βΓ} (h : TM2Computable id id g)
    (hg : ∀ a, g (ea a) = eb (f a)) : TM2Computable ea eb f where
  toTM2ComputableAux := h.toTM2ComputableAux
  outputsFun a := by
    have h' := h.outputsFun (ea a)
    rw [hg a] at h'
    exact h'

theorem exists_outputsInTime {f : α → β} (h : TM2Computable ea eb f) (a : α) :
    ∃ t, Nonempty (TM2OutputsInTime h.tm ((ea a).map h.inputAlphabet.invFun)
      (some ((eb (f a)).map h.outputAlphabet.invFun)) t) :=
  ⟨(h.outputsFun a).steps, ⟨⟨h.outputsFun a, le_rfl⟩⟩⟩

end TM2Computable

namespace Bridge

theorem map_refl_invFun {X : Type} (l : List X) : l.map (Equiv.refl X).invFun = l :=
  List.map_id l

theorem exists_code_of_partrec {g : ℕ →. ℕ} (hg : Partrec g) :
    ∃ c : ToPartrec.Code, ∀ n, c.eval [n] = (g n).map fun m => [m] := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 hg)
  refine ⟨c, fun n => ?_⟩
  have h := hc (⟨[n], rfl⟩ : List.Vector ℕ 1)
  have hh : List.Vector.head (⟨[n], rfl⟩ : List.Vector ℕ 1) = n := rfl
  rw [hh] at h
  rw [h]
  simp only [Part.map_eq_map]
  rfl

end Bridge

open PartrecToTM2 in

theorem _root_.Partrec.tm2PartComputable_trList [Primcodable α] [Primcodable β] {f : α →. β}
    (hf : Partrec f) :
    Nonempty (TM2PartComputable (fun a => trList [Encodable.encode a])
      (fun b => trList [Encodable.encode b]) f) := by
  have hg : Partrec fun n : ℕ =>
      Part.bind (Encodable.decode (α := α) n) fun a => (f a).map Encodable.encode :=
    Partrec.nat_iff.2 hf
  obtain ⟨c, hc⟩ := Bridge.exists_code_of_partrec hg
  have hcode : ∀ a, c.eval [Encodable.encode a] = (f a).map fun b => [Encodable.encode b] := by
    intro a
    rw [hc]
    simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_map]
    rfl
  refine ⟨⟨⟨finTM2 c, Equiv.refl _, Equiv.refl _⟩, fun a => ?_⟩⟩
  simp only [Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
  rw [finTM2_eval, hcode, Part.map_map]
  rfl

open PartrecToTM2 in

theorem _root_.Computable.tm2Computable_trList [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Computable f) :
    Nonempty (TM2Computable (fun a => trList [Encodable.encode a])
      (fun b => trList [Encodable.encode b]) f) :=
  let ⟨h⟩ := Partrec.tm2PartComputable_trList (f := fun a => Part.some (f a)) hf
  ⟨h.toTM2Computable⟩

end Turing

end M3

section M4

namespace Turing

namespace Bridge

open PartrecToTM2 Encodable

section FindInv

variable {α β : Type} [Primcodable α] [DecidableEq β]

noncomputable def findInv (e : α → β) (b : β) : Part α :=
  Nat.rfindOpt fun k => (decode k : Option α).bind fun a => if e a = b then some a else none

theorem findInv_apply {e : α → β} (he : Function.Injective e) (a : α) :
    findInv e (e a) = Part.some a := by
  have hdom : (findInv e (e a)).Dom :=
    Nat.rfindOpt_dom.2 ⟨encode a, a, by simp [encodek]⟩
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  have hval : (findInv e (e a)).get hdom = a := by
    simp only [Option.mem_def, Option.bind_eq_some_iff] at hk
    obtain ⟨a', -, h2⟩ := hk
    split_ifs at h2 with hea
    exact (Option.some_inj.1 h2) ▸ he hea
  have hmem := Part.get_mem hdom
  rw [hval] at hmem
  exact Part.eq_some_iff.2 hmem

theorem partrec_findInv [Primcodable β] {e : α → β} (he : Computable e) : Partrec (findInv e) := by
  have hc : Computable fun q : (β × ℕ) × α => decide (e q.2 = q.1.1) :=
    Primrec.eq.decide.to_comp.comp (he.comp Computable.snd) (Computable.fst.comp Computable.fst)
  have hs : Computable₂ fun (q : β × ℕ) (a : α) => if e a = q.1 then some a else none :=
    (Computable.cond hc (Computable.option_some.comp Computable.snd)
      (Computable.const none)).of_eq fun q => by simp only [Bool.cond_decide]
  exact Partrec.rfindOpt (Computable.option_bind (Computable.decode.comp Computable.snd) hs)

end FindInv

section Pack

variable {Γ : Type} [Fintype Γ]

noncomputable def idx : Γ ≃ Fin (Fintype.card Γ) :=
  Fintype.equivFin Γ

noncomputable def blk (x : Γ) : List Bool :=
  List.replicate (idx x : ℕ) false ++ [true]

noncomputable def bitsOf (l : List Γ) : List Bool :=
  l.reverse.flatMap blk

def ofBits (L : List Bool) : ℕ :=
  L.foldr Nat.bit 0

noncomputable def pack (l : List Γ) : ℕ :=
  ofBits (bitsOf l)

def bitΓ' (b : Bool) : Γ' :=
  if b then Γ'.bit1 else Γ'.bit0

theorem bitΓ'_injective : Function.Injective bitΓ' := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem ofBits_cons (b : Bool) (L : List Bool) : ofBits (b :: L) = Nat.bit b (ofBits L) :=
  rfl

theorem bits_ofBits_append_true (L R : List Bool) (hR : (ofBits R).bits = R) :
    (ofBits (L ++ true :: R)).bits = L ++ true :: R := by
  induction L with
  | nil =>
    rw [List.nil_append, ofBits_cons, Nat.bits_append_bit _ _ (fun _ => rfl), hR]
  | cons b L ih =>
    have hne : ofBits (L ++ true :: R) ≠ 0 := by
      intro h0
      have h1 := ih
      rw [h0, Nat.zero_bits] at h1
      exact absurd h1.symm (by simp)
    rw [List.cons_append, ofBits_cons, Nat.bits_append_bit _ _ (fun h => absurd h hne), ih]

theorem bits_ofBits_flatMap (zs : List Γ) : (ofBits (zs.flatMap blk)).bits = zs.flatMap blk := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have e : (z :: zs).flatMap blk = List.replicate (idx z : ℕ) false ++ true :: zs.flatMap blk := by
      simp [blk]
    rw [e]
    exact bits_ofBits_append_true _ _ ih

theorem bits_pack (l : List Γ) : (pack l).bits = bitsOf l :=
  bits_ofBits_flatMap l.reverse

theorem trNat_pack (l : List Γ) : trNat (pack l) = (bitsOf l).map bitΓ' := by
  rw [trNat_eq_map_bits, bits_pack]
  rfl

theorem replicate_false_append_true_inj :
    ∀ (i j : ℕ) (R S : List Bool),
      List.replicate i false ++ true :: R = List.replicate j false ++ true :: S → i = j ∧ R = S
  | 0, 0, R, S, h => ⟨rfl, (List.cons.inj h).2⟩
  | 0, _ + 1, _, _, h => absurd (List.cons.inj h).1 (by decide)
  | _ + 1, 0, _, _, h => absurd (List.cons.inj h).1 (by decide)
  | i + 1, j + 1, R, S, h => by
    have ⟨hij, hRS⟩ := replicate_false_append_true_inj i j R S (List.cons.inj h).2
    exact ⟨congrArg (· + 1) hij, hRS⟩

theorem flatMap_blk_injective : Function.Injective fun zs : List Γ => zs.flatMap blk := by
  intro zs₁
  induction zs₁ with
  | nil =>
    intro zs₂ h
    cases zs₂ with
    | nil => rfl
    | cons z zs => exact absurd h.symm (by simp [blk])
  | cons z₁ zs₁ ih =>
    intro zs₂ h
    cases zs₂ with
    | nil => exact absurd h (by simp [blk])
    | cons z₂ zs₂ =>
      simp only [List.flatMap_cons, blk, List.append_assoc, List.singleton_append] at h
      obtain ⟨hij, hR⟩ := replicate_false_append_true_inj _ _ _ _ h
      rw [idx.injective (Fin.ext hij), ih hR]

theorem pack_injective : Function.Injective (pack : List Γ → ℕ) := by
  intro l₁ l₂ h
  have h1 : bitsOf l₁ = bitsOf l₂ := by rw [← bits_pack, ← bits_pack, h]
  exact List.reverse_injective (flatMap_blk_injective h1)

theorem primrec_nat_bit : Primrec₂ Nat.bit :=
  (Primrec.cond Primrec.fst (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).of_eq fun _ => rfl

theorem primrec_ofBits : Primrec ofBits :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (primrec_nat_bit.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

theorem primrec_bitsOf [Primcodable Γ] : Primrec (bitsOf : List Γ → List Bool) :=
  (Primrec.list_flatMap Primrec.list_reverse ((Primrec.dom_finite blk).comp Primrec.snd).to₂).of_eq
    fun _ => rfl

theorem primrec_pack [Primcodable Γ] : Primrec (pack : List Γ → ℕ) :=
  primrec_ofBits.comp primrec_bitsOf

end Pack

end Bridge

end Turing

end M4

section M5

namespace Turing

namespace Bridge

open PartrecToTM2 ToPartrec StateTransition

theorem reaches_of_step {σ : Type*} {f : σ → Option σ} {a b : σ} (h : f a = some b) :
    Reaches f a b :=
  Relation.ReflTransGen.single h

theorem reaches_head {σ : Type*} {f : σ → Option σ} {a b c : σ} (h : f a = some b)
    (h' : Reaches f b c) : Reaches f a c :=
  Relation.ReflTransGen.head h h'

theorem eval_eq_some_of_reaches {σ : Type*} {f : σ → Option σ} {a b : σ} (h : Reaches f a b)
    (hb : f b = none) : eval f a = Part.some b :=
  Part.eq_some_iff.2 (mem_eval.2 ⟨h, hb⟩)

theorem eval_of_sim {σ₁ σ₂ : Type*} {f : σ₁ → Option σ₁} {F : σ₂ → Option σ₂} (emb : σ₁ → σ₂)
    (hsim : ∀ a b, f a = some b → F (emb a) = some (emb b)) (a : σ₁) :
    eval F (emb a) = (eval f a).bind fun b => eval F (emb b) := by
  have hreach : ∀ {a b : σ₁}, Reaches f a b → Reaches F (emb a) (emb b) := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail (hsim _ _ hstep)
  have key : ∀ {y x : σ₂}, Relation.ReflTransGen (fun a b => b ∈ F a) y x → F x = none →
      ∀ a', y = emb a' → ∃ b, b ∈ eval f a' := by
    intro y x hy hx0
    induction hy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro a' hya
      rcases hfa : f a' with _ | b
      · exact ⟨a', mem_eval.2 ⟨Relation.ReflTransGen.refl, hfa⟩⟩
      · subst hya
        rw [hsim a' b hfa] at hx0
        cases hx0
    | head hyz _ ih =>
      intro a' hya
      rcases hfa : f a' with _ | b
      · exact ⟨a', mem_eval.2 ⟨Relation.ReflTransGen.refl, hfa⟩⟩
      · subst hya
        have hyz' : F (emb a') = some _ := hyz
        rw [hsim a' b hfa] at hyz'
        obtain ⟨d, hd⟩ := ih b (Option.some_inj.1 hyz').symm
        refine ⟨d, ?_⟩
        rw [reaches_eval (reaches_of_step hfa)]
        exact hd
  ext x
  constructor
  · intro hx
    obtain ⟨hR, hx0⟩ := mem_eval.1 hx
    obtain ⟨b, hb⟩ := key hR hx0 a rfl
    refine Part.mem_bind_iff.2 ⟨b, hb, ?_⟩
    rwa [← reaches_eval (hreach (mem_eval.1 hb).1)]
  · intro hx
    obtain ⟨b, hb, hxb⟩ := Part.mem_bind_iff.1 hx
    rwa [reaches_eval (hreach (mem_eval.1 hb).1)]

inductive BK : Type
  | inp
  | out
  | work (k : K')
  deriving DecidableEq, Fintype

abbrev Γb (αΓ βΓ : Type) : BK → Type
  | .inp => αΓ
  | .out => βΓ
  | .work _ => Γ'

inductive Lab (αΓ Q : Type) (N : ℕ) : Type
  | start
  | read
  | write (x : αΓ)
  | run (q : Q)
  | dec (j : Fin (N + 1))
  deriving Fintype

def bstk {αΓ βΓ : Type} (i : List αΓ) (o : List βΓ) (w : K' → List Γ') : ∀ k, List (Γb αΓ βΓ k)
  | .inp => i
  | .out => o
  | .work k => w k

section Stacks

variable {αΓ βΓ : Type}

theorem update_bstk_inp (i : List αΓ) (o : List βΓ) (w : K' → List Γ') (u : List αΓ) :
    Function.update (bstk i o w) BK.inp u = bstk u o w := by
  funext k
  cases k <;> rfl

theorem update_bstk_out (i : List αΓ) (o : List βΓ) (w : K' → List Γ') (u : List βΓ) :
    Function.update (bstk i o w) BK.out u = bstk i u w := by
  funext k
  cases k <;> rfl

theorem update_bstk_work (i : List αΓ) (o : List βΓ) (w : K' → List Γ') (k : K') (u : List Γ') :
    Function.update (bstk i o w) (BK.work k) u = bstk i o (Function.update w k u) := by
  funext k'
  cases k' with
  | inp => rfl
  | out => rfl
  | work k' =>
    by_cases h : k' = k
    · subst h
      rw [Function.update_self]
      exact (Function.update_self k' u w).symm
    · rw [Function.update_of_ne (fun e => h (BK.work.inj e))]
      exact (Function.update_of_ne h u w).symm

end Stacks

section Machine

variable (αΓ βΓ : Type) [Fintype αΓ] [Fintype βΓ]

abbrev BLab (c : Code) : Type :=
  Lab αΓ {x // x ∈ codeLabels c} (Fintype.card βΓ)

def readNext (c : Code) : Option αΓ → BLab αΓ βΓ c
  | none => .run (mainLabel c)
  | some x => .write x

def decSucc {N : ℕ} (j : Fin (N + 1)) : Fin (N + 1) :=
  ⟨min (j + 1) N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def isBit1 : Option Γ' → Bool
  | some .bit1 => true
  | some .bit0 => false
  | some .cons => false
  | some .consₗ => false
  | none => false

def isBit0 : Option Γ' → Bool
  | some .bit0 => true
  | some .bit1 => false
  | some .cons => false
  | some .consₗ => false
  | none => false

noncomputable def decStmt (c : Code) (j : Fin (Fintype.card βΓ + 1)) :
    TM2.Stmt (Γb αΓ βΓ) (BLab αΓ βΓ c) (Option αΓ × Option Γ') :=
  .branch (fun s => isBit1 s.2)
    (if h : (j : ℕ) < Fintype.card βΓ then
      .load (fun _ => (none, none))
        (.push BK.out (fun _ => (idx (Γ := βΓ)).symm ⟨j, h⟩) (.goto fun _ => .dec 0))
    else .load (fun _ => (none, none)) .halt)
    (.branch (fun s => isBit0 s.2)
      (.load (fun _ => (none, none)) (.goto fun _ => .dec (decSucc j)))
      (.load (fun _ => (none, none)) .halt))

noncomputable def bridgeProg (c : Code) :
    BLab αΓ βΓ c → TM2.Stmt (Γb αΓ βΓ) (BLab αΓ βΓ c) (Option αΓ × Option Γ')
  | .start => .push (BK.work K'.main) (fun _ => Γ'.cons) (.goto fun _ => .read)
  | .read => .pop BK.inp (fun s o => (o, s.2)) (.goto fun s => readNext αΓ βΓ c s.1)
  | .write x => .load (fun _ => (none, none))
      (pushRevListStmt (BK.work K'.main) ((blk x).map bitΓ').reverse (.goto fun _ => .read))
  | .run q => liftStmt BK.work Lab.run (some (.dec 0)) Prod.snd (fun s v => (s.1, v))
      (restrict (codeLabels c) (mainLabel c) tr q)
  | .dec j => .pop (BK.work K'.main) (fun s o => (s.1, o)) (decStmt αΓ βΓ c j)

noncomputable abbrev bridgeTM (c : Code) : FinTM2 where
  K := BK
  k₀ := BK.inp
  k₁ := BK.out
  Γ := Γb αΓ βΓ
  Λ := BLab αΓ βΓ c
  main := .start
  σ := Option αΓ × Option Γ'
  initialState := (none, none)
  m := bridgeProg αΓ βΓ c

variable (c : Code)

theorem step_start (i : List αΓ) (o : List βΓ) (m : List Γ') :
    TM2.step (bridgeProg αΓ βΓ c) ⟨some .start, (none, none), bstk i o (K'.elim m [] [] [])⟩ =
      some ⟨some .read, (none, none), bstk i o (K'.elim (Γ'.cons :: m) [] [] [])⟩ := by
  simp only [TM2.step, bridgeProg, TM2.stepAux, bstk, K'.elim, update_bstk_work, K'.elim_update_main]

theorem step_read_cons (x : αΓ) (i : List αΓ) (o : List βΓ) (w : K' → List Γ') :
    TM2.step (bridgeProg αΓ βΓ c) ⟨some .read, (none, none), bstk (x :: i) o w⟩ =
      some ⟨some (.write x), (some x, none), bstk i o w⟩ := by
  simp only [TM2.step, bridgeProg, TM2.stepAux, bstk, List.head?_cons, List.tail_cons,
    update_bstk_inp, readNext]

theorem step_read_nil (o : List βΓ) (w : K' → List Γ') :
    TM2.step (bridgeProg αΓ βΓ c) ⟨some .read, (none, none), bstk [] o w⟩ =
      some ⟨some (.run (mainLabel c)), (none, none), bstk [] o w⟩ := by
  simp only [TM2.step, bridgeProg, TM2.stepAux, bstk, List.head?_nil, List.tail_nil,
    update_bstk_inp, readNext]

theorem step_write (x : αΓ) (v : Option αΓ × Option Γ') (i : List αΓ) (o : List βΓ) (m : List Γ') :
    TM2.step (bridgeProg αΓ βΓ c) ⟨some (.write x), v, bstk i o (K'.elim m [] [] [])⟩ =
      some ⟨some .read, (none, none), bstk i o (K'.elim ((blk x).map bitΓ' ++ m) [] [] [])⟩ := by
  simp only [TM2.step, bridgeProg, TM2.stepAux, stepAux_pushRevListStmt, List.reverse_reverse, bstk,
    K'.elim, update_bstk_work, K'.elim_update_main]

theorem step_dec_bit0 (j : Fin (Fintype.card βΓ + 1)) (o : List βΓ) (rest : List Γ') :
    TM2.step (bridgeProg αΓ βΓ c)
        ⟨some (.dec j), (none, none), bstk [] o (K'.elim (Γ'.bit0 :: rest) [] [] [])⟩ =
      some ⟨some (.dec (decSucc j)), (none, none), bstk [] o (K'.elim rest [] [] [])⟩ := by
  simp only [TM2.step, bridgeProg, decStmt, TM2.stepAux, bstk, K'.elim, List.head?_cons,
    List.tail_cons, update_bstk_work, K'.elim_update_main, isBit0, isBit1, cond_false, cond_true]

theorem step_dec_bit1 (j : Fin (Fintype.card βΓ + 1)) (h : (j : ℕ) < Fintype.card βΓ) (o : List βΓ)
    (rest : List Γ') :
    TM2.step (bridgeProg αΓ βΓ c)
        ⟨some (.dec j), (none, none), bstk [] o (K'.elim (Γ'.bit1 :: rest) [] [] [])⟩ =
      some ⟨some (.dec 0), (none, none),
        bstk [] ((idx (Γ := βΓ)).symm ⟨j, h⟩ :: o) (K'.elim rest [] [] [])⟩ := by
  simp only [TM2.step, bridgeProg, decStmt, TM2.stepAux, bstk, K'.elim, List.head?_cons,
    List.tail_cons, update_bstk_work, K'.elim_update_main, isBit1, cond_true, dif_pos h,
    update_bstk_out]

theorem step_dec_cons (j : Fin (Fintype.card βΓ + 1)) (o : List βΓ) (rest : List Γ') :
    TM2.step (bridgeProg αΓ βΓ c)
        ⟨some (.dec j), (none, none), bstk [] o (K'.elim (Γ'.cons :: rest) [] [] [])⟩ =
      some ⟨none, (none, none), bstk [] o (K'.elim rest [] [] [])⟩ := by
  simp only [TM2.step, bridgeProg, decStmt, TM2.stepAux, bstk, K'.elim, List.head?_cons,
    List.tail_cons, update_bstk_work, K'.elim_update_main, isBit0, isBit1, cond_false]

theorem reaches_read (l : List αΓ) (m : List Γ') :
    Reaches (TM2.step (bridgeProg αΓ βΓ c))
      ⟨some .read, (none, none), bstk l [] (K'.elim m [] [] [])⟩
      ⟨some (.run (mainLabel c)), (none, none),
        bstk [] [] (K'.elim ((bitsOf l).map bitΓ' ++ m) [] [] [])⟩ := by
  induction l generalizing m with
  | nil =>
    have e : (bitsOf ([] : List αΓ)).map bitΓ' ++ m = m := rfl
    rw [e]
    exact reaches_of_step (step_read_nil αΓ βΓ c [] _)
  | cons x l ih =>
    have e : (bitsOf (x :: l)).map bitΓ' ++ m = (bitsOf l).map bitΓ' ++ ((blk x).map bitΓ' ++ m) := by
      simp [bitsOf]
    rw [e]
    exact reaches_head (step_read_cons αΓ βΓ c x l [] _)
      (reaches_head (step_write αΓ βΓ c x _ l [] m) (ih _))

theorem reaches_start (l : List αΓ) :
    Reaches (TM2.step (bridgeProg αΓ βΓ c))
      ⟨some .start, (none, none), bstk l [] (K'.elim [] [] [] [])⟩
      ⟨some (.run (mainLabel c)), (none, none), bstk [] [] (K'.elim (trList [pack l]) [] [] [])⟩ := by
  have e : trList [pack l] = (bitsOf l).map bitΓ' ++ [Γ'.cons] := by
    simp [trList, trNat_pack]
  rw [e]
  exact reaches_head (step_start αΓ βΓ c l [] []) (reaches_read αΓ βΓ c l [Γ'.cons])

theorem reaches_count (o : List βΓ) (rest : List Γ') :
    ∀ (i : ℕ) (j j' : Fin (Fintype.card βΓ + 1)), (j' : ℕ) = j + i → (j : ℕ) + i ≤ Fintype.card βΓ →
      Reaches (TM2.step (bridgeProg αΓ βΓ c))
        ⟨some (.dec j), (none, none), bstk [] o (K'.elim (List.replicate i Γ'.bit0 ++ rest) [] [] [])⟩
        ⟨some (.dec j'), (none, none), bstk [] o (K'.elim rest [] [] [])⟩ := by
  intro i
  induction i with
  | zero =>
    intro j j' hj' _
    have : j' = j := Fin.ext (by simpa using hj')
    subst this
    exact Relation.ReflTransGen.refl
  | succ i ih =>
    intro j j' hj' hle
    have hs : ((decSucc j : Fin (Fintype.card βΓ + 1)) : ℕ) = j + 1 := by
      simp only [decSucc]
      exact Nat.min_eq_left (by omega)
    refine reaches_head (step_dec_bit0 αΓ βΓ c j o (List.replicate i Γ'.bit0 ++ rest))
      (ih (decSucc j) j' ?_ ?_)
    · rw [hs, hj']
      omega
    · rw [hs]
      omega

theorem reaches_dec (zs o : List βΓ) :
    Reaches (TM2.step (bridgeProg αΓ βΓ c))
      ⟨some (.dec 0), (none, none),
        bstk [] o (K'.elim ((zs.flatMap blk).map bitΓ' ++ [Γ'.cons]) [] [] [])⟩
      ⟨none, (none, none), bstk [] (zs.reverse ++ o) (K'.elim [] [] [] [])⟩ := by
  induction zs generalizing o with
  | nil => exact reaches_of_step (step_dec_cons αΓ βΓ c 0 o [])
  | cons z zs ih =>
    have e : ((z :: zs).flatMap blk).map bitΓ' ++ [Γ'.cons] =
        List.replicate (idx z : ℕ) Γ'.bit0 ++ Γ'.bit1 :: ((zs.flatMap blk).map bitΓ' ++ [Γ'.cons]) := by
      simp [blk, bitΓ', List.map_replicate]
    rw [e]
    have hz : (idx z : ℕ) < Fintype.card βΓ := (idx z).isLt
    have h1 := reaches_count αΓ βΓ c o (Γ'.bit1 :: ((zs.flatMap blk).map bitΓ' ++ [Γ'.cons]))
      (idx z) 0 ⟨idx z, by omega⟩ (by simp) (by simp)
    have h2 := step_dec_bit1 αΓ βΓ c ⟨idx z, by omega⟩ hz o ((zs.flatMap blk).map bitΓ' ++ [Γ'.cons])
    have hsym : (idx (Γ := βΓ)).symm ⟨(idx z : ℕ), hz⟩ = z := by
      simp
    rw [hsym] at h2
    have e2 : (z :: zs).reverse ++ o = zs.reverse ++ z :: o := by simp
    rw [e2]
    exact h1.trans (reaches_head h2 (ih (z :: o)))

theorem reaches_dec_pack (l' : List βΓ) :
    Reaches (TM2.step (bridgeProg αΓ βΓ c))
      ⟨some (.dec 0), (none, none), bstk [] [] (K'.elim (trList [pack l']) [] [] [])⟩
      ⟨none, (none, none), bstk [] l' (K'.elim [] [] [] [])⟩ := by
  have e : trList [pack l'] = (l'.reverse.flatMap blk).map bitΓ' ++ [Γ'.cons] := by
    simp [trList, trNat_pack, bitsOf]
  have h := reaches_dec αΓ βΓ c l'.reverse []
  rw [List.reverse_reverse, List.append_nil] at h
  rw [e]
  exact h

def embCfg (d : TM2.Cfg (fun _ : K' => Γ') {x // x ∈ codeLabels c} (Option Γ')) :
    TM2.Cfg (Γb αΓ βΓ) (BLab αΓ βΓ c) (Option αΓ × Option Γ') :=
  liftCfg BK.work Lab.run (some (.dec 0)) (fun v => ((none : Option αΓ), v))
    (fun S => bstk (βΓ := βΓ) [] [] S) d

theorem step_embCfg (a b : TM2.Cfg (fun _ : K' => Γ') {x // x ∈ codeLabels c} (Option Γ'))
    (h : TM2.step (restrict (codeLabels c) (mainLabel c) tr) a = some b) :
    TM2.step (bridgeProg αΓ βΓ c) (embCfg αΓ βΓ c a) = some (embCfg αΓ βΓ c b) := by
  obtain ⟨_ | q, v, S⟩ := a
  · cases h
  · have hb : TM2.stepAux (restrict (codeLabels c) (mainLabel c) tr q) v S = b := Option.some_inj.1 h
    subst hb
    exact congrArg some
      (stepAux_liftStmt BK.work Lab.run (some (.dec 0)) Prod.snd (fun s v => (s.1, v))
        (fun v => ((none : Option αΓ), v)) (fun _ => rfl) (fun _ _ => rfl)
        (fun S => bstk (βΓ := βΓ) [] [] S) (fun _ _ => rfl)
        (fun S k u => update_bstk_work [] [] S k u) _ v S)

omit [Fintype αΓ] in
theorem embCfg_initList (n : ℕ) :
    embCfg αΓ βΓ c (initList (finTM2 c) (trList [n])) =
      ⟨some (.run (mainLabel c)), (none, none), bstk [] [] (K'.elim (trList [n]) [] [] [])⟩ := by
  simp only [embCfg, liftCfg, initList_stk]
  rfl

omit [Fintype αΓ] in
theorem embCfg_haltList (w : List ℕ) :
    embCfg αΓ βΓ c (haltList (finTM2 c) (trList w)) =
      ⟨some (.dec 0), (none, none), bstk [] [] (K'.elim (trList w) [] [] [])⟩ := by
  simp only [embCfg, liftCfg, haltList_stk]
  rfl

theorem eval_run (n : ℕ) :
    eval (TM2.step (bridgeProg αΓ βΓ c))
        ⟨some (.run (mainLabel c)), (none, none), bstk [] [] (K'.elim (trList [n]) [] [] [])⟩ =
      (c.eval [n]).bind fun w => eval (TM2.step (bridgeProg αΓ βΓ c))
        ⟨some (.dec 0), (none, none), bstk [] [] (K'.elim (trList w) [] [] [])⟩ := by
  have h := eval_of_sim (embCfg αΓ βΓ c) (step_embCfg αΓ βΓ c) (initList (finTM2 c) (trList [n]))
  rw [embCfg_initList] at h
  rw [h]
  have h3 : eval (TM2.step (restrict (codeLabels c) (mainLabel c) tr))
      (initList (finTM2 c) (trList [n])) =
        (c.eval [n]).map fun w => haltList (finTM2 c) (trList w) :=
    finTM2_eval c [n]
  rw [h3]
  refine (Part.bind_map _ _ _).trans ?_
  congr 1
  funext w
  simp only [embCfg_haltList]

theorem bridge_eval {g : List αΓ →. List βΓ}
    (hc : ∀ l, c.eval [pack l] = (g l).map fun l' => [pack l']) (l : List αΓ) :
    eval (TM2.step (bridgeProg αΓ βΓ c)) ⟨some .start, (none, none), bstk l [] (K'.elim [] [] [] [])⟩ =
      (g l).map fun l' => ⟨none, (none, none), bstk [] l' (K'.elim [] [] [] [])⟩ := by
  rw [reaches_eval (reaches_start αΓ βΓ c l), eval_run, hc l]
  refine (Part.bind_map _ _ _).trans (Eq.trans ?_ (Part.bind_some_eq_map _ _))
  congr 1
  funext l'
  exact eval_eq_some_of_reaches (reaches_dec_pack αΓ βΓ c l') rfl

theorem initList_bridgeTM (l : List αΓ) :
    initList (bridgeTM αΓ βΓ c) l = ⟨some .start, (none, none), bstk l [] (K'.elim [] [] [] [])⟩ := by
  refine cfg_ext rfl rfl fun k => ?_
  cases k with
  | inp => rfl
  | out => rfl
  | work k => cases k <;> rfl

theorem haltList_bridgeTM (l' : List βΓ) :
    haltList (bridgeTM αΓ βΓ c) l' = ⟨none, (none, none), bstk [] l' (K'.elim [] [] [] [])⟩ := by
  refine cfg_ext rfl rfl fun k => ?_
  cases k with
  | inp => rfl
  | out => rfl
  | work k => cases k <;> rfl

noncomputable def bridgePartComputable {g : List αΓ →. List βΓ}
    (hc : ∀ l, c.eval [pack l] = (g l).map fun l' => [pack l']) :
    TM2PartComputable (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g where
  tm := bridgeTM αΓ βΓ c
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  evals l := by
    simp only [id, Equiv.invFun_as_coe, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    rw [initList_bridgeTM]
    refine (bridge_eval αΓ βΓ c hc l).trans ?_
    congr 1
    funext l'
    exact (haltList_bridgeTM αΓ βΓ c l').symm

theorem bridgePartComputable_finite {g : List αΓ →. List βΓ}
    (hc : ∀ l, c.eval [pack l] = (g l).map fun l' => [pack l']) (k : BK) :
    Finite ((bridgePartComputable αΓ βΓ c hc).tm.Γ k) := by
  change Finite (Γb αΓ βΓ k)
  cases k <;> infer_instance

end Machine

end Bridge

end Turing

end M5

section M6

namespace Computability

noncomputable instance primcodableΓ' : Primcodable Γ' :=
  Primcodable.ofFintypeEquiv Γ'

theorem encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  have hpos : ∀ p : PosNum, Turing.PartrecToTM2.trPosNum p = (encodePosNum p).map Turing.Bridge.bitΓ' := by
    intro p
    induction p with
    | one => rfl
    | bit0 p ih => simp only [Turing.PartrecToTM2.trPosNum, encodePosNum, List.map_cons, ih]; rfl
    | bit1 p ih => simp only [Turing.PartrecToTM2.trPosNum, encodePosNum, List.map_cons, ih]; rfl
  have hnum : Turing.PartrecToTM2.trNat n = (encodeNat n).map Turing.Bridge.bitΓ' := by
    show Turing.PartrecToTM2.trNum (n : Num) = (encodeNum (n : Num)).map Turing.Bridge.bitΓ'
    cases (n : Num) with
    | zero => rfl
    | pos p => exact hpos p
  have hbits : Turing.PartrecToTM2.trNat n = n.bits.map Turing.Bridge.bitΓ' :=
    Turing.PartrecToTM2.trNat_eq_map_bits n
  exact List.map_injective_iff.2 Turing.Bridge.bitΓ'_injective (hnum.symm.trans hbits)

theorem primrec_encodeNat : Primrec encodeNat :=
  Nat.primrec_bits.of_eq fun n => (encodeNat_eq_bits n).symm

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro m n h
  rw [← decode_encodeNat m, h, decode_encodeNat]

def binEncode {α : Type} [Encodable α] (a : α) : List Bool :=
  encodeNat (Encodable.encode a)

theorem binEncode_nat (n : ℕ) : binEncode n = encodeNat n :=
  rfl

theorem binEncode_injective {α : Type} [Encodable α] : Function.Injective (binEncode : α → List Bool) :=
  encodeNat_injective.comp Encodable.encode_injective

theorem primrec_binEncode {α : Type} [Primcodable α] : Primrec (binEncode : α → List Bool) :=
  primrec_encodeNat.comp Primrec.encode

end Computability

namespace Turing

open Computability Bridge

variable {α β αΓ βΓ : Type}

theorem _root_.Partrec.tm2PartComputable_list [Primcodable αΓ] [Primcodable βΓ] [Fintype αΓ]
    [Fintype βΓ] {g : List αΓ →. List βΓ} (hg : Partrec g) :
    ∃ h : TM2PartComputable (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g,
      ∀ k, Finite (h.tm.Γ k) := by
  have hn : Partrec fun n : ℕ => (findInv (pack : List αΓ → ℕ) n).bind fun l => (g l).map pack :=
    (partrec_findInv primrec_pack.to_comp).bind
      ((hg.comp Computable.snd).map (primrec_pack.to_comp.comp Computable.snd).to₂)
  obtain ⟨c, hc⟩ := exists_code_of_partrec hn
  have hc' : ∀ l, c.eval [pack l] = (g l).map fun l' => [pack l'] := by
    intro l
    rw [hc, findInv_apply pack_injective, Part.bind_some, Part.map_map]
    rfl
  exact ⟨bridgePartComputable αΓ βΓ c hc', fun k => bridgePartComputable_finite αΓ βΓ c hc' k⟩

theorem _root_.Computable.tm2Computable_list [Primcodable αΓ] [Primcodable βΓ] [Fintype αΓ]
    [Fintype βΓ] {g : List αΓ → List βΓ} (hg : Computable g) :
    ∃ h : TM2Computable (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g,
      ∀ k, Finite (h.tm.Γ k) := by
  obtain ⟨h, hfin⟩ := Partrec.tm2PartComputable_list (g := fun l => Part.some (g l)) hg
  exact ⟨h.toTM2Computable, hfin⟩

theorem _root_.Partrec.tm2PartComputable [Primcodable α] [Primcodable β] [Primcodable αΓ]
    [Primcodable βΓ] [Fintype αΓ] [Fintype βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {f : α →. β}
    (hf : Partrec f) (hea : Computable ea) (hea_inj : Function.Injective ea) (heb : Computable eb) :
    Nonempty (TM2PartComputable ea eb f) := by
  classical
  obtain ⟨h, -⟩ := Partrec.tm2PartComputable_list (αΓ := αΓ) (βΓ := βΓ)
    (g := fun L => (findInv ea L).bind fun a => (f a).map eb)
    ((partrec_findInv hea).bind ((hf.comp Computable.snd).map (heb.comp Computable.snd).to₂))
  exact ⟨h.ofList fun a => by rw [findInv_apply hea_inj, Part.bind_some]⟩

theorem _root_.Computable.tm2Computable [Primcodable α] [Primcodable β] [Primcodable αΓ]
    [Primcodable βΓ] [Fintype αΓ] [Fintype βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : Computable f) (hea : Computable ea) (hea_inj : Function.Injective ea) (heb : Computable eb) :
    Nonempty (TM2Computable ea eb f) :=
  let ⟨h⟩ := Partrec.tm2PartComputable (f := fun a => Part.some (f a)) hf hea hea_inj heb
  ⟨h.toTM2Computable⟩

theorem _root_.Computable.tm2Computable_of_decode [Primcodable α] [Primcodable β] [Primcodable αΓ]
    [Primcodable βΓ] [Fintype αΓ] [Fintype βΓ] {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (hf : Computable f) {dec : List αΓ → α} (hdec : Computable dec) (hdec_ea : ∀ a, dec (ea a) = a)
    (heb : Computable eb) : Nonempty (TM2Computable ea eb f) := by
  obtain ⟨h, -⟩ := Computable.tm2Computable_list (αΓ := αΓ) (βΓ := βΓ)
    (g := fun L => eb (f (dec L))) (heb.comp (hf.comp hdec))
  exact ⟨h.ofList fun a => by rw [hdec_ea]⟩

theorem _root_.Computable.tm2Computable_encoding [Primcodable α] [Primcodable β] [Primcodable αΓ]
    [Primcodable βΓ] [Fintype αΓ] [Fintype βΓ] {f : α → β} (hf : Computable f) (ea : Encoding α αΓ)
    (eb : Encoding β βΓ) (hdec : Computable ea.decode) (heb : Computable eb.encode) :
    Nonempty (TM2Computable ea.encode eb.encode f) := by
  obtain ⟨h, -⟩ := Partrec.tm2PartComputable_list (αΓ := αΓ) (βΓ := βΓ)
    (g := fun L => ((ea.decode L : Option α) : Part α).map fun a => eb.encode (f a))
    ((Computable.ofOption hdec).map (heb.comp (hf.comp Computable.snd)).to₂)
  exact ⟨(h.ofList (f := fun a => Part.some (f a)) fun a => by
    simp [ea.decode_encode]).toTM2Computable⟩

theorem _root_.ComputablePred.tm2Computable_decide [Primcodable α] [Primcodable αΓ] [Primcodable βΓ]
    [Fintype αΓ] [Fintype βΓ] {ea : α → List αΓ} {p : α → Prop} [DecidablePred p]
    (hp : ComputablePred p) {e : Bool → βΓ} (hea : Computable ea) (hea_inj : Function.Injective ea) :
    Nonempty (TM2Computable ea (fun b => [e b]) fun a => decide (p a)) :=
  Computable.tm2Computable hp.decide hea hea_inj (Primrec.dom_finite fun b => [e b]).to_comp

theorem _root_.Computable.tm2Computable_bin [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Computable f) : Nonempty (TM2Computable (binEncode : α → List Bool) binEncode f) :=
  hf.tm2Computable primrec_binEncode.to_comp binEncode_injective primrec_binEncode.to_comp

end Turing

end M6

section M7

namespace TM1212

abbrev Co := ℤ × ℤ × ℤ × ℤ × ℤ

def toW (c : Co) : WeierstrassCurve ℤ := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

def P1 (c : Co) (_r s _t : ℤ) : ℤ := c.1 + 2 * s
def P2 (c : Co) (r s _t : ℤ) : ℤ := c.2.1 - s * c.1 + 3 * r - s ^ 2
def P3 (c : Co) (r _s t : ℤ) : ℤ := c.2.2.1 + r * c.1 + 2 * t
def P4 (c : Co) (r s t : ℤ) : ℤ :=
  c.2.2.2.1 - s * c.2.2.1 + 2 * r * c.2.1 - (t + r * s) * c.1 + 3 * r ^ 2 - 2 * s * t
def P6 (c : Co) (r _s t : ℤ) : ℤ :=
  c.2.2.2.2 + r * c.2.2.2.1 + r ^ 2 * c.2.1 + r ^ 3 - t * c.2.2.1 - t ^ 2 - r * t * c.1

def dvdB (q : ℕ) (z : ℤ) : Bool := decide (z.natAbs % q = 0)

def okB (p : ℕ) (c : Co) (r s t : ℤ) : Bool :=
  dvdB p (P1 c r s t) && dvdB (p ^ 2) (P2 c r s t) && dvdB (p ^ 3) (P3 c r s t) &&
    dvdB (p ^ 4) (P4 c r s t) && dvdB (p ^ 6) (P6 c r s t)

def qdiv (z : ℤ) (q : ℕ) : ℤ := if z < 0 then -((z.natAbs / q : ℕ) : ℤ) else ((z.natAbs / q : ℕ) : ℤ)

def searchLen (p : ℕ) : ℕ := p ^ 18
def rOf (p j : ℕ) : ℤ := ((j % p ^ 6 : ℕ) : ℤ)
def sOf (p j : ℕ) : ℤ := ((j / p ^ 6 % p ^ 6 : ℕ) : ℤ)
def tOf (p j : ℕ) : ℤ := ((j / p ^ 6 / p ^ 6 : ℕ) : ℤ)

def cond (p : ℕ) (c : Co) (j : ℕ) : Bool := okB p c (rOf p j) (sOf p j) (tOf p j)

def found (p : ℕ) (c : Co) : ℕ := (List.range (searchLen p)).findIdx (cond p c)

def newC (p : ℕ) (c : Co) (r s t : ℤ) : Co :=
  (qdiv (P1 c r s t) p, qdiv (P2 c r s t) (p ^ 2), qdiv (P3 c r s t) (p ^ 3), qdiv (P4 c r s t) (p ^ 4),
    qdiv (P6 c r s t) (p ^ 6))

def step (p : ℕ) (c : Co) : Co :=
  if found p c < searchLen p then newC p c (rOf p (found p c)) (sOf p (found p c)) (tOf p (found p c))
  else c

def disc (c : Co) : ℤ :=
  -(c.1 ^ 2 + 4 * c.2.1) ^ 2 *
      (c.1 ^ 2 * c.2.2.2.2 + 4 * c.2.1 * c.2.2.2.2 - c.1 * c.2.2.1 * c.2.2.2.1 + c.2.1 * c.2.2.1 ^ 2 -
        c.2.2.2.1 ^ 2) -
    8 * (2 * c.2.2.2.1 + c.1 * c.2.2.1) ^ 3 - 27 * (c.2.2.1 ^ 2 + 4 * c.2.2.2.2) ^ 2 +
    9 * (c.1 ^ 2 + 4 * c.2.1) * (2 * c.2.2.2.1 + c.1 * c.2.2.1) * (c.2.2.1 ^ 2 + 4 * c.2.2.2.2)

def fuel (c : Co) : ℕ := (disc c).natAbs + 1

def minModel (p : ℕ) (c : Co) : Co := (step p)^[fuel c] c

def F (c : Co) (x y : ℤ) : ℤ :=
  y ^ 2 + c.1 * x * y + c.2.2.1 * y - (x ^ 3 + c.2.1 * x ^ 2 + c.2.2.2.1 * x + c.2.2.2.2)

def count (p : ℕ) (c : Co) : ℕ :=
  ((List.range p).map fun x =>
    ((List.range p).map fun y => if p ∣ (F c (x : ℤ) (y : ℤ)).natAbs then 1 else 0).sum).sum

def tr (p : ℕ) (c : Co) : ℤ := (p : ℤ) - (count p (minModel p c) : ℤ)

def eps (p : ℕ) (c : Co) : ℤ := if p ∣ (disc (minModel p c)).natAbs then 0 else (p : ℤ)

def bpair (t e : ℤ) (k : ℕ) : ℤ × ℤ := (fun x : ℤ × ℤ => (x.2, t * x.2 - e * x.1))^[k] (1, t)

def bval (p : ℕ) (c : Co) (k : ℕ) : ℤ := (bpair (tr p c) (eps p c) k).1

def mult (p n : ℕ) : ℕ := Nat.findGreatest (fun k => p ^ k ∣ n) n

def aval (c : Co) (n : ℕ) : ℤ :=
  if n = 0 then 0
  else ((List.range (n + 1)).map fun p => if p.Prime ∧ p ∣ n then bval p c (mult p n) else 1).prod

def dprod (W : WeierstrassCurve ℚ) : ℕ := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den

def sc (q : ℚ) (D i : ℕ) : ℤ := q.num * ((D ^ i / q.den : ℕ) : ℤ)

def intModel (W : WeierstrassCurve ℚ) : Co :=
  (sc W.a₁ (dprod W) 1, sc W.a₂ (dprod W) 2, sc W.a₃ (dprod W) 3, sc W.a₄ (dprod W) 4, sc W.a₆ (dprod W) 6)

def aFun (x : OMA.S_mo_376258.Input) : ℤ := aval (intModel x.1) x.2

end TM1212

end M7

section M8

namespace TM1212

open WeierstrassCurve

theorem disc_eq (c : Co) : disc c = (toW c).Δ := by
  simp only [disc, toW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]

theorem equation_variableChange_iff {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)
    (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r) ((C.u : F) ^ 3 * y + C.s * (C.u : F) ^ 2 * x + C.t) ↔
      (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have key : ∀ a b : F, a = (C.u : F) ^ 6 * b → (a = 0 ↔ b = 0) := by
    intro a b h
    rw [h]
    constructor
    · intro h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hu)
    · intro h0
      rw [h0, mul_zero]
  rw [Affine.equation_iff', Affine.equation_iff']
  apply key
  simp only [WeierstrassCurve.toAffine, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem card_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card {xy : F × F // (C • W).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  let e : F × F ≃ F × F :=
    { toFun := fun xy => ((C.u : F) ^ 2 * xy.1 + C.r, (C.u : F) ^ 3 * xy.2 + C.s * (C.u : F) ^ 2 * xy.1 + C.t)
      invFun := fun XY => ((XY.1 - C.r) / (C.u : F) ^ 2, (XY.2 - C.s * (XY.1 - C.r) - C.t) / (C.u : F) ^ 3)
      left_inv := by
        intro xy
        ext
        · simp only
          field_simp
          ring
        · simp only
          field_simp
          ring
      right_inv := by
        intro XY
        ext
        · simp only
          field_simp
          ring
        · simp only
          field_simp
          ring }
  exact Nat.card_congr (e.subtypeEquiv (fun xy => (equation_variableChange_iff W C xy.1 xy.2).symm))

theorem card_map_ringEquiv {F F' : Type*} [CommRing F] [CommRing F'] (e : F ≃+* F') (W : WeierstrassCurve F) :
    Nat.card {xy : F' × F' // (W.map (e : F →+* F')).toAffine.Equation xy.1 xy.2} =
      Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} := by
  symm
  refine Nat.card_congr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv ?_)
  intro xy
  exact (Affine.map_equation W.toAffine e.injective xy.1 xy.2).symm

theorem list_sum_range_map {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem list_prod_range_map {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (p : ℕ) [NeZero p] (g : ZMod p → M) :
    ∑ x : ZMod p, g x = ∑ k ∈ Finset.range p, g (k : ZMod p) := by
  refine Finset.sum_nbij' (fun x => x.val) (fun k => (k : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro x _
    simp [ZMod.val_lt]
  · intro k _
    simp
  · intro x _
    simp
  · intro k hk
    have hk' : k < p := by simpa using hk
    simp [ZMod.val_natCast_of_lt hk']
  · intro x _
    simp

theorem equation_zmod_iff (p : ℕ) [Fact p.Prime] (c : Co) (x y : ℕ) :
    ((toW c).map (Int.castRingHom (ZMod p))).toAffine.Equation (x : ZMod p) (y : ZMod p) ↔
      p ∣ (F c (x : ℤ) (y : ℤ)).natAbs := by
  rw [Affine.equation_iff', ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [F, toW, WeierstrassCurve.toAffine, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, eq_intCast]
  push_cast
  rfl

theorem flatMap_singleton_eq_map (l : List ℕ) :
    List.flatMap (fun a : ℕ => [(a : ℤ)]) l = l.map (fun a : ℕ => (a : ℤ)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem range_cast_eq (p : ℕ) :
    (List.range p >>= fun a => pure (a : ℤ) : List ℤ) = (List.range p).map (fun a : ℕ => (a : ℤ)) := by
  simp only [bind, pure]
  exact flatMap_singleton_eq_map _

theorem count_eq_sum (p : ℕ) (c : Co) :
    count p c = ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range p,
      if p ∣ (F c (k : ℤ) (l : ℤ)).natAbs then 1 else 0 := by
  rw [count, range_cast_eq, List.map_map, list_sum_range_map]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Function.comp_apply]
  rw [List.map_map, list_sum_range_map]
  rfl

theorem count_eq_card (p : ℕ) [Fact p.Prime] (c : Co) :
    count p c = Nat.card {xy : ZMod p × ZMod p //
      ((toW c).map (Int.castRingHom (ZMod p))).toAffine.Equation xy.1 xy.2} := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  rw [count_eq_sum, sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  exact if_congr (equation_zmod_iff p c x y).symm rfl rfl

theorem mult_eq (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) : mult p n = n.factorization p := by
  unfold mult
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(Nat.factorization_lt p hn).le, fun _ => Nat.ordProj_dvd n p, ?_⟩
  intro k hk _ hdvd
  have := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
  omega

theorem aval_eq_prod (c : Co) (n : ℕ) (hn : n ≠ 0) :
    aval c n = ∏ p ∈ n.primeFactors, bval p c (n.factorization p) := by
  rw [aval, if_neg hn, list_prod_range_map]
  have hsub : n.primeFactors ⊆ Finset.range (n + 1) := fun p hp => by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp)
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have h := Nat.mem_primeFactors.mp hp
    rw [if_pos ⟨h.1, h.2.1⟩, mult_eq p n h.1 hn]
  · intro p _ hp
    rw [if_neg]
    intro h
    exact hp (Nat.mem_primeFactors.mpr ⟨h.1, h.2, hn⟩)

theorem aval_zero (c : Co) : aval c 0 = 0 := by
  simp [aval]

theorem aval_one (c : Co) : aval c 1 = 1 := by
  rw [aval_eq_prod c 1 one_ne_zero]
  simp

theorem aval_mul (c : Co) (m n : ℕ) (h : m.Coprime n) : aval c (m * n) = aval c m * aval c n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [(Nat.coprime_zero_left n).mp h]
    simp [aval_zero, aval_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp h]
    simp [aval_zero, aval_one]
  have hm' : m ≠ 0 := hm.ne'
  have hn' : n ≠ 0 := hn.ne'
  rw [aval_eq_prod c _ (mul_ne_zero hm' hn'), aval_eq_prod c _ hm', aval_eq_prod c _ hn',
    Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.factorization_mul hm' hn', Finsupp.add_apply]
    have hpn : ¬ p ∣ n := by
      intro hd
      have hp' := Nat.mem_primeFactors.mp hp
      exact Finset.disjoint_left.mp h.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr ⟨hp'.1, hd, hn'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.factorization_mul hm' hn', Finsupp.add_apply]
    have hpm : ¬ p ∣ m := by
      intro hd
      have hp' := Nat.mem_primeFactors.mp hp
      exact Finset.disjoint_left.mp h.disjoint_primeFactors (Nat.mem_primeFactors.mpr ⟨hp'.1, hd, hm'⟩) hp
    rw [Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]

theorem bval_zero (p : ℕ) (c : Co) : bval p c 0 = 1 := rfl

theorem bval_one (p : ℕ) (c : Co) : bval p c 1 = tr p c := rfl

theorem bval_succ_succ (p : ℕ) (c : Co) (k : ℕ) :
    bval p c (k + 2) = tr p c * bval p c (k + 1) - eps p c * bval p c k := by
  unfold bval bpair
  simp only [Function.iterate_succ_apply']

theorem aval_prime (c : Co) (p : ℕ) (hp : p.Prime) : aval c p = tr p c := by
  rw [aval_eq_prod c p hp.ne_zero, hp.primeFactors, Finset.prod_singleton, hp.factorization_self]
  rfl

theorem aval_pow_eq (c : Co) (p : ℕ) (hp : p.Prime) (j : ℕ) : aval c (p ^ j) = bval p c j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, aval_one]
    rfl
  · rw [aval_eq_prod c _ (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow hj.ne' hp,
      Finset.prod_singleton, hp.factorization_pow]
    simp

theorem aval_prime_pow (c : Co) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    aval c (p ^ (k + 2)) = tr p c * aval c (p ^ (k + 1)) - eps p c * aval c (p ^ k) := by
  rw [aval_pow_eq c p hp, aval_pow_eq c p hp, aval_pow_eq c p hp, bval_succ_succ]

end TM1212

end M8

section M9

namespace TM1212

open WeierstrassCurve

section Gen

variable {A B : Type*} [CommRing A] [CommRing B]

def Q1 (W : WeierstrassCurve A) (_r s _t : A) : A := W.a₁ + 2 * s
def Q2 (W : WeierstrassCurve A) (r s _t : A) : A := W.a₂ - s * W.a₁ + 3 * r - s ^ 2
def Q3 (W : WeierstrassCurve A) (r _s t : A) : A := W.a₃ + r * W.a₁ + 2 * t
def Q4 (W : WeierstrassCurve A) (r s t : A) : A :=
  W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t
def Q6 (W : WeierstrassCurve A) (r _s t : A) : A :=
  W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁

theorem vc1 (C : VariableChange A) (W : WeierstrassCurve A) :
    (C • W).a₁ = (C.u⁻¹ : Aˣ) * Q1 W C.r C.s C.t := rfl
theorem vc2 (C : VariableChange A) (W : WeierstrassCurve A) :
    (C • W).a₂ = (C.u⁻¹ : Aˣ) ^ 2 * Q2 W C.r C.s C.t := rfl
theorem vc3 (C : VariableChange A) (W : WeierstrassCurve A) :
    (C • W).a₃ = (C.u⁻¹ : Aˣ) ^ 3 * Q3 W C.r C.s C.t := rfl
theorem vc4 (C : VariableChange A) (W : WeierstrassCurve A) :
    (C • W).a₄ = (C.u⁻¹ : Aˣ) ^ 4 * Q4 W C.r C.s C.t := rfl
theorem vc6 (C : VariableChange A) (W : WeierstrassCurve A) :
    (C • W).a₆ = (C.u⁻¹ : Aˣ) ^ 6 * Q6 W C.r C.s C.t := rfl

theorem map_Q1 (f : A →+* B) (W : WeierstrassCurve A) (r s t : A) :
    f (Q1 W r s t) = Q1 (W.map f) (f r) (f s) (f t) := by simp [Q1, map_ofNat]
theorem map_Q2 (f : A →+* B) (W : WeierstrassCurve A) (r s t : A) :
    f (Q2 W r s t) = Q2 (W.map f) (f r) (f s) (f t) := by simp [Q2, map_ofNat]
theorem map_Q3 (f : A →+* B) (W : WeierstrassCurve A) (r s t : A) :
    f (Q3 W r s t) = Q3 (W.map f) (f r) (f s) (f t) := by simp [Q3, map_ofNat]
theorem map_Q4 (f : A →+* B) (W : WeierstrassCurve A) (r s t : A) :
    f (Q4 W r s t) = Q4 (W.map f) (f r) (f s) (f t) := by simp [Q4, map_ofNat]
theorem map_Q6 (f : A →+* B) (W : WeierstrassCurve A) (r s t : A) :
    f (Q6 W r s t) = Q6 (W.map f) (f r) (f s) (f t) := by simp [Q6, map_ofNat]

end Gen

theorem P1_eq (c : Co) (r s t : ℤ) : P1 c r s t = Q1 (toW c) r s t := rfl
theorem P2_eq (c : Co) (r s t : ℤ) : P2 c r s t = Q2 (toW c) r s t := rfl
theorem P3_eq (c : Co) (r s t : ℤ) : P3 c r s t = Q3 (toW c) r s t := rfl
theorem P4_eq (c : Co) (r s t : ℤ) : P4 c r s t = Q4 (toW c) r s t := rfl
theorem P6_eq (c : Co) (r s t : ℤ) : P6 c r s t = Q6 (toW c) r s t := rfl

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_coe_le_one (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one x

theorem norm_alg_le_one (x : ℤ_[p]) : ‖algebraMap ℤ_[p] ℚ_[p] x‖ ≤ 1 := norm_coe_le_one x

theorem norm_add_dom {x y : ℚ_[p]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem norm_add_le_of {x y : ℚ_[p]} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x + y‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_of {x y : ℚ_[p]} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]; exact norm_add_le_of hx (by rwa [norm_neg])

theorem norm_num_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  have := Padic.norm_int_le_one (p := p) (n : ℤ)
  simpa using this

theorem term_le (k x b : ℚ_[p]) (n m : ℕ) (hk : ‖k‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hx : 1 ≤ ‖x‖) (hnm : n ≤ m) :
    ‖k * x ^ n * b‖ ≤ ‖x‖ ^ m := by
  rw [norm_mul, norm_mul, norm_pow]
  have h1 : ‖x‖ ^ n ≤ ‖x‖ ^ m := pow_le_pow_right₀ hx hnm
  have h0 : 0 ≤ ‖x‖ ^ n := by positivity
  calc ‖k‖ * ‖x‖ ^ n * ‖b‖ ≤ 1 * ‖x‖ ^ n * 1 := by gcongr
    _ ≤ ‖x‖ ^ m := by simpa using h1

theorem isIntegral_norms (W : WeierstrassCurve ℚ_[p]) (h : IsIntegral ℤ_[p] W) :
    ‖W.a₁‖ ≤ 1 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₃‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1 ∧
      ‖W.b₂‖ ≤ 1 ∧ ‖W.b₄‖ ≤ 1 ∧ ‖W.b₆‖ ≤ 1 ∧ ‖W.b₈‖ ≤ 1 := by
  obtain ⟨Wi, rfl⟩ := h.integral
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_b₂, map_b₄, map_b₆, map_b₈]
  exact ⟨norm_alg_le_one _, norm_alg_le_one _, norm_alg_le_one _, norm_alg_le_one _, norm_alg_le_one _,
    norm_alg_le_one _, norm_alg_le_one _, norm_alg_le_one _, norm_alg_le_one _⟩

theorem unit_mul_inv (u : (ℚ_[p])ˣ) (n : ℕ) : (u : ℚ_[p]) ^ n * ((u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) ^ n = 1 := by
  rw [← mul_pow, Units.mul_inv, one_pow]

theorem norm_le_one_of_eq (u : (ℚ_[p])ˣ) (n : ℕ) (x y : ℚ_[p]) (hu : ‖(u : ℚ_[p])‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (h : y = ((u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) ^ n * x) : ‖x‖ ≤ 1 := by
  have hx : x = (u : ℚ_[p]) ^ n * y := by
    rw [h, ← mul_assoc, unit_mul_inv, one_mul]
  rw [hx, norm_mul, norm_pow]
  have : ‖(u : ℚ_[p])‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  calc ‖(u : ℚ_[p])‖ ^ n * ‖y‖ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

theorem norm_three (h3 : p ≠ 3) : ‖(3 : ℚ_[p])‖ = 1 := by
  have := (Padic.norm_natCast_eq_one_iff (p := p) (n := 3)).2
    ((Nat.coprime_primes hp.out Nat.prime_three).2 h3)
  simpa using this

theorem norm_four (h3 : p = 3) : ‖(4 : ℚ_[p])‖ = 1 := by
  subst h3
  have := (Padic.norm_natCast_eq_one_iff (p := 3) (n := 4)).2 (by norm_num)
  simpa using this

theorem rst_integral (W : WeierstrassCurve ℚ_[p]) (C : VariableChange ℚ_[p])
    (hW : IsIntegral ℤ_[p] W) (hCW : IsIntegral ℤ_[p] (C • W)) (hu : ‖(C.u : ℚ_[p])‖ ≤ 1) :
    ‖C.r‖ ≤ 1 ∧ ‖C.s‖ ≤ 1 ∧ ‖C.t‖ ≤ 1 := by
  obtain ⟨ha1, ha2, ha3, ha4, ha6, hb2, hb4, hb6, hb8⟩ := isIntegral_norms W hW
  obtain ⟨ka1, ka2, ka3, ka4, ka6, kb2, kb4, kb6, kb8⟩ := isIntegral_norms _ hCW
  have h2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by simpa using norm_num_le_one (p := p) 2
  have h3 : ‖(3 : ℚ_[p])‖ ≤ 1 := by simpa using norm_num_le_one (p := p) 3
  have h4 : ‖(4 : ℚ_[p])‖ ≤ 1 := by simpa using norm_num_le_one (p := p) 4

  have hr : ‖C.r‖ ≤ 1 := by
    by_contra hr
    push Not at hr
    have hr1 : 1 ≤ ‖C.r‖ := hr.le
    by_cases hp3 : p = 3
    ·
      have hE := norm_le_one_of_eq C.u 6 (W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3) _ hu kb6
        (variableChange_b₆ W C)
      have hrest : ‖W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂‖ ≤ ‖C.r‖ ^ 2 := by
        refine norm_add_le_of (norm_add_le_of ?_ ?_) ?_
        · simpa using term_le 1 C.r W.b₆ 0 2 (by simp) hb6 hr1 (by norm_num)
        · simpa using term_le 2 C.r W.b₄ 1 2 h2 hb4 hr1 (by norm_num)
        · simpa using term_le 1 C.r W.b₂ 2 2 (by simp) hb2 hr1 le_rfl
      have hlead : ‖4 * C.r ^ 3‖ = ‖C.r‖ ^ 3 := by rw [norm_mul, norm_pow, norm_four hp3, one_mul]
      have hlt : ‖C.r‖ ^ 2 < ‖C.r‖ ^ 3 := pow_lt_pow_right₀ hr (by norm_num)
      have := norm_add_dom (x := 4 * C.r ^ 3) (y := W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂)
        (by rw [hlead]; exact hrest.trans_lt hlt)
      rw [show 4 * C.r ^ 3 + (W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂) =
        W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3 by ring, hlead] at this
      have : 1 < ‖C.r‖ ^ 3 := one_lt_pow₀ hr (by norm_num)
      linarith
    · have hE := norm_le_one_of_eq C.u 8
        (W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂ + 3 * C.r ^ 4) _ hu kb8
        (variableChange_b₈ W C)
      have hrest : ‖W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂‖ ≤ ‖C.r‖ ^ 3 := by
        refine norm_add_le_of (norm_add_le_of (norm_add_le_of ?_ ?_) ?_) ?_
        · simpa using term_le 1 C.r W.b₈ 0 3 (by simp) hb8 hr1 (by norm_num)
        · simpa using term_le 3 C.r W.b₆ 1 3 h3 hb6 hr1 (by norm_num)
        · simpa using term_le 3 C.r W.b₄ 2 3 h3 hb4 hr1 (by norm_num)
        · simpa using term_le 1 C.r W.b₂ 3 3 (by simp) hb2 hr1 le_rfl
      have hlead : ‖3 * C.r ^ 4‖ = ‖C.r‖ ^ 4 := by rw [norm_mul, norm_pow, norm_three hp3, one_mul]
      have hlt : ‖C.r‖ ^ 3 < ‖C.r‖ ^ 4 := pow_lt_pow_right₀ hr (by norm_num)
      have := norm_add_dom (x := 3 * C.r ^ 4)
        (y := W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂)
        (by rw [hlead]; exact hrest.trans_lt hlt)
      rw [show 3 * C.r ^ 4 + (W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂) =
        W.b₈ + 3 * C.r * W.b₆ + 3 * C.r ^ 2 * W.b₄ + C.r ^ 3 * W.b₂ + 3 * C.r ^ 4 by ring, hlead] at this
      have : 1 < ‖C.r‖ ^ 4 := one_lt_pow₀ hr (by norm_num)
      linarith

  have hs : ‖C.s‖ ≤ 1 := by
    by_contra hs
    push Not at hs
    have hs1 : 1 ≤ ‖C.s‖ := hs.le
    have hE := norm_le_one_of_eq C.u 2 (Q2 W C.r C.s C.t) _ hu ka2 (vc2 C W)
    have hrest : ‖W.a₂ - C.s * W.a₁ + 3 * C.r‖ ≤ ‖C.s‖ := by
      refine norm_add_le_of (norm_sub_le_of (ha2.trans hs1) ?_) ?_
      · rw [norm_mul]; calc ‖C.s‖ * ‖W.a₁‖ ≤ ‖C.s‖ * 1 := by gcongr
          _ = ‖C.s‖ := mul_one _
      · rw [norm_mul]; calc ‖(3 : ℚ_[p])‖ * ‖C.r‖ ≤ 1 * 1 := by gcongr
          _ ≤ ‖C.s‖ := by linarith
    have hlead : ‖-C.s ^ 2‖ = ‖C.s‖ ^ 2 := by rw [norm_neg, norm_pow]
    have hlt : ‖C.s‖ < ‖C.s‖ ^ 2 := by nlinarith
    have := norm_add_dom (x := -C.s ^ 2) (y := W.a₂ - C.s * W.a₁ + 3 * C.r)
      (by rw [hlead]; exact hrest.trans_lt hlt)
    rw [show -C.s ^ 2 + (W.a₂ - C.s * W.a₁ + 3 * C.r) = Q2 W C.r C.s C.t by simp only [Q2]; ring,
      hlead] at this
    nlinarith

  have ht : ‖C.t‖ ≤ 1 := by
    by_contra ht
    push Not at ht
    have ht1 : 1 ≤ ‖C.t‖ := ht.le
    have hE := norm_le_one_of_eq C.u 6 (Q6 W C.r C.s C.t) _ hu ka6 (vc6 C W)
    have hrest : ‖W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.r * C.t * W.a₁‖ ≤ ‖C.t‖ := by
      have hr' : ‖C.r‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
      have hr'' : ‖C.r‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hr
      refine norm_sub_le_of (norm_sub_le_of (norm_add_le_of (norm_add_le_of (norm_add_le_of ?_ ?_) ?_) ?_) ?_) ?_
      · exact ha6.trans ht1
      · rw [norm_mul]; calc ‖C.r‖ * ‖W.a₄‖ ≤ 1 * 1 := by gcongr
          _ ≤ ‖C.t‖ := by linarith
      · rw [norm_mul, norm_pow]; calc ‖C.r‖ ^ 2 * ‖W.a₂‖ ≤ 1 * 1 := by gcongr
          _ ≤ ‖C.t‖ := by linarith
      · rw [norm_pow]; linarith
      · rw [norm_mul]; calc ‖C.t‖ * ‖W.a₃‖ ≤ ‖C.t‖ * 1 := by gcongr
          _ = ‖C.t‖ := mul_one _
      · rw [norm_mul, norm_mul]; calc ‖C.r‖ * ‖C.t‖ * ‖W.a₁‖ ≤ 1 * ‖C.t‖ * 1 := by gcongr
          _ = ‖C.t‖ := by ring
    have hlead : ‖-C.t ^ 2‖ = ‖C.t‖ ^ 2 := by rw [norm_neg, norm_pow]
    have hlt : ‖C.t‖ < ‖C.t‖ ^ 2 := by nlinarith
    have := norm_add_dom (x := -C.t ^ 2)
      (y := W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.r * C.t * W.a₁)
      (by rw [hlead]; exact hrest.trans_lt hlt)
    rw [show -C.t ^ 2 + (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.r * C.t * W.a₁) =
      Q6 W C.r C.s C.t by simp only [Q6]; ring, hlead] at this
    nlinarith
  exact ⟨hr, hs, ht⟩

end Padic

end TM1212

end M9

section M10

namespace TM1212

open WeierstrassCurve

def toWR (c : Co) (A : Type*) [CommRing A] : WeierstrassCurve A := (toW c).map (Int.castRingHom A)

theorem toWR_map (c : Co) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (toWR c A).map f = toWR c B := by
  rw [toWR, toWR, map_map, RingHom.ext_int (f.comp (Int.castRingHom A)) (Int.castRingHom B)]

theorem toWR_Δ (c : Co) (A : Type*) [CommRing A] : (toWR c A).Δ = ((disc c : ℤ) : A) := by
  rw [toWR, map_Δ, disc_eq]; rfl

theorem dvdB_iff (q : ℕ) (z : ℤ) : dvdB q z = true ↔ (q : ℤ) ∣ z := by
  rw [dvdB, decide_eq_true_iff, Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero]

theorem qdiv_mul (z : ℤ) (q : ℕ) (h : (q : ℤ) ∣ z) : qdiv z q * q = z := by
  rw [Int.natCast_dvd] at h
  obtain ⟨k, hk⟩ := h
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp only [zero_mul, Int.natAbs_eq_zero] at hk
    subst hk; simp [qdiv]
  have hdiv : z.natAbs / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq]
  unfold qdiv
  rcases Int.natAbs_eq z with hz | hz
  · have : ¬ z < 0 := by omega
    rw [if_neg this, hdiv]
    rw [hz, hk]; push_cast; ring
  · by_cases hz0 : z < 0
    · rw [if_pos hz0, hdiv]
      rw [hz, hk]; push_cast; ring
    · rw [if_neg hz0, hdiv]
      rw [hz, hk] at *; push_cast at *; nlinarith

theorem qdiv_cast (z : ℤ) (q : ℕ) (hq : q ≠ 0) (h : (q : ℤ) ∣ z) : ((qdiv z q : ℤ) : ℚ) = (z : ℚ) / q := by
  have h1 := congrArg (fun x : ℤ => (x : ℚ)) (qdiv_mul z q h)
  simp only [Int.cast_mul, Int.cast_natCast] at h1
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  rw [← h1]; field_simp

theorem okB_iff (p : ℕ) (c : Co) (r s t : ℤ) :
    okB p c r s t = true ↔ ((p : ℤ) ∣ P1 c r s t ∧ ((p ^ 2 : ℕ) : ℤ) ∣ P2 c r s t ∧
      ((p ^ 3 : ℕ) : ℤ) ∣ P3 c r s t ∧ ((p ^ 4 : ℕ) : ℤ) ∣ P4 c r s t ∧ ((p ^ 6 : ℕ) : ℤ) ∣ P6 c r s t) := by
  simp only [okB, Bool.and_eq_true, dvdB_iff, and_assoc]

theorem Q1_toWR (c : Co) (A : Type*) [CommRing A] (r s t : ℤ) :
    Q1 (toWR c A) (r : A) (s : A) (t : A) = ((P1 c r s t : ℤ) : A) :=
  (map_Q1 (Int.castRingHom A) (toW c) r s t).symm
theorem Q2_toWR (c : Co) (A : Type*) [CommRing A] (r s t : ℤ) :
    Q2 (toWR c A) (r : A) (s : A) (t : A) = ((P2 c r s t : ℤ) : A) :=
  (map_Q2 (Int.castRingHom A) (toW c) r s t).symm
theorem Q3_toWR (c : Co) (A : Type*) [CommRing A] (r s t : ℤ) :
    Q3 (toWR c A) (r : A) (s : A) (t : A) = ((P3 c r s t : ℤ) : A) :=
  (map_Q3 (Int.castRingHom A) (toW c) r s t).symm
theorem Q4_toWR (c : Co) (A : Type*) [CommRing A] (r s t : ℤ) :
    Q4 (toWR c A) (r : A) (s : A) (t : A) = ((P4 c r s t : ℤ) : A) :=
  (map_Q4 (Int.castRingHom A) (toW c) r s t).symm
theorem Q6_toWR (c : Co) (A : Type*) [CommRing A] (r s t : ℤ) :
    Q6 (toWR c A) (r : A) (s : A) (t : A) = ((P6 c r s t : ℤ) : A) :=
  (map_Q6 (Int.castRingHom A) (toW c) r s t).symm

def pU (p : ℕ) (hp : p ≠ 0) : ℚˣ := Units.mk0 (p : ℚ) (by exact_mod_cast hp)

theorem toWR_newC (p : ℕ) (hp : p ≠ 0) (c : Co) (r s t : ℤ) (h : okB p c r s t = true) :
    toWR (newC p c r s t) ℚ = (⟨pU p hp, r, s, t⟩ : VariableChange ℚ) • toWR c ℚ := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := (okB_iff p c r s t).1 h
  have hm : ∀ (i : ℕ) (z : ℤ), ((p ^ i : ℕ) : ℤ) ∣ z →
      ((qdiv z (p ^ i) : ℤ) : ℚ) = (((pU p hp)⁻¹ : ℚˣ) : ℚ) ^ i * (z : ℚ) := by
    intro i z hz
    rw [qdiv_cast z (p ^ i) (pow_ne_zero _ hp) hz, pU, Units.val_inv_eq_inv_val, Units.val_mk0]
    push_cast
    rw [inv_pow, div_eq_inv_mul]
  ext
  · show ((qdiv (P1 c r s t) p : ℤ) : ℚ) = (((pU p hp)⁻¹ : ℚˣ) : ℚ) * Q1 (toWR c ℚ) (r : ℚ) (s : ℚ) (t : ℚ)
    have e := hm 1 (P1 c r s t) (by simpa using h1)
    simp only [pow_one] at e
    rw [Q1_toWR, e]
  · show ((qdiv (P2 c r s t) (p ^ 2) : ℤ) : ℚ) =
      (((pU p hp)⁻¹ : ℚˣ) : ℚ) ^ 2 * Q2 (toWR c ℚ) (r : ℚ) (s : ℚ) (t : ℚ)
    rw [Q2_toWR, ← hm 2 _ h2]
  · show ((qdiv (P3 c r s t) (p ^ 3) : ℤ) : ℚ) =
      (((pU p hp)⁻¹ : ℚˣ) : ℚ) ^ 3 * Q3 (toWR c ℚ) (r : ℚ) (s : ℚ) (t : ℚ)
    rw [Q3_toWR, ← hm 3 _ h3]
  · show ((qdiv (P4 c r s t) (p ^ 4) : ℤ) : ℚ) =
      (((pU p hp)⁻¹ : ℚˣ) : ℚ) ^ 4 * Q4 (toWR c ℚ) (r : ℚ) (s : ℚ) (t : ℚ)
    rw [Q4_toWR, ← hm 4 _ h4]
  · show ((qdiv (P6 c r s t) (p ^ 6) : ℤ) : ℚ) =
      (((pU p hp)⁻¹ : ℚˣ) : ℚ) ^ 6 * Q6 (toWR c ℚ) (r : ℚ) (s : ℚ) (t : ℚ)
    rw [Q6_toWR, ← hm 6 _ h6]

theorem found_le (p : ℕ) (c : Co) : found p c ≤ searchLen p := by
  have := List.findIdx_le_length (p := cond p c) (xs := List.range (searchLen p))
  simpa [found] using this

theorem cond_found (p : ℕ) (c : Co) (h : found p c < searchLen p) : cond p c (found p c) = true := by
  have h' : List.findIdx (cond p c) (List.range (searchLen p)) < (List.range (searchLen p)).length := by
    simpa [found] using h
  have := List.findIdx_getElem (w := h')
  simpa [found] using this

theorem step_cases (p : ℕ) (c : Co) :
    (found p c = searchLen p ∧ step p c = c) ∨
      (∃ r s t : ℤ, okB p c r s t = true ∧ step p c = newC p c r s t) := by
  rcases (found_le p c).lt_or_eq with h | h
  · right
    refine ⟨rOf p (found p c), sOf p (found p c), tOf p (found p c), cond_found p c h, ?_⟩
    rw [step, if_pos h]
  · left
    exact ⟨h, by rw [step, if_neg (by omega)]⟩

theorem step_orbit (p : ℕ) (hp : p ≠ 0) (c : Co) : ∃ C : VariableChange ℚ, toWR (step p c) ℚ = C • toWR c ℚ := by
  rcases step_cases p c with ⟨-, h⟩ | ⟨r, s, t, hok, h⟩
  · exact ⟨1, by rw [h, one_smul]⟩
  · exact ⟨_, by rw [h, toWR_newC p hp c r s t hok]⟩

theorem iter_orbit (p : ℕ) (hp : p ≠ 0) (c : Co) (n : ℕ) :
    ∃ C : VariableChange ℚ, toWR ((step p)^[n] c) ℚ = C • toWR c ℚ := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := step_orbit p hp ((step p)^[n] c)
    refine ⟨C' * C, ?_⟩
    rw [Function.iterate_succ_apply', hC', hC, mul_smul]

theorem disc_newC (p : ℕ) (hp : p ≠ 0) (c : Co) (r s t : ℤ) (h : okB p c r s t = true) :
    disc (newC p c r s t) * (p : ℤ) ^ 12 = disc c := by
  have e := congrArg WeierstrassCurve.Δ (toWR_newC p hp c r s t h)
  rw [variableChange_Δ, toWR_Δ, toWR_Δ] at e
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have : ((disc (newC p c r s t) * (p : ℤ) ^ 12 : ℤ) : ℚ) = ((disc c : ℤ) : ℚ) := by
    push_cast
    rw [e]
    simp only [pU, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
  exact_mod_cast this

theorem step_fixed (p : ℕ) (c : Co) (h : found p c = searchLen p) (n : ℕ) : (step p)^[n] c = c := by
  have h1 : step p c = c := by rw [step, if_neg (by omega)]
  exact Function.iterate_fixed h1 n

theorem exhausted_minModel (p : ℕ) (hp : 2 ≤ p) (c : Co) (hc : disc c ≠ 0) :
    found p (minModel p c) = searchLen p := by
  by_contra hne
  have hlt : found p (minModel p c) < searchLen p := lt_of_le_of_ne (found_le _ _) hne

  have hall : ∀ k ≤ fuel c, found p ((step p)^[k] c) < searchLen p := by
    intro k hk
    by_contra hk'
    have hk'' : found p ((step p)^[k] c) = searchLen p := le_antisymm (found_le _ _) (by omega)
    have := step_fixed p _ hk'' (fuel c - k)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk] at this
    rw [minModel, this] at hlt
    omega
  have hp0 : p ≠ 0 := by omega
  have hdisc : ∀ k ≤ fuel c, disc ((step p)^[k] c) * (p : ℤ) ^ (12 * k) = disc c := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' := hall k (by omega)
      rcases step_cases p ((step p)^[k] c) with ⟨h1, -⟩ | ⟨r, s, t, hok, hst⟩
      · omega
      · rw [Function.iterate_succ_apply', hst]
        have e := disc_newC p hp0 _ r s t hok
        rw [← ih (by omega), ← e]
        ring
  have hdvd : (p : ℤ) ^ (12 * fuel c) ∣ disc c := ⟨_, by rw [← hdisc (fuel c) le_rfl, mul_comm]⟩
  have hle : ((p : ℤ) ^ (12 * fuel c)).natAbs ≤ (disc c).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  have h2 : 2 ^ (12 * fuel c) ≤ p ^ (12 * fuel c) := Nat.pow_le_pow_left hp _
  have h3 : fuel c < 2 ^ (12 * fuel c) := by
    calc fuel c < 2 ^ fuel c := Nat.lt_two_pow_self
      _ ≤ 2 ^ (12 * fuel c) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hF : fuel c = (disc c).natAbs + 1 := rfl
  omega

end TM1212

end M10

section M11

namespace TM1212

open WeierstrassCurve IsDedekindDomain HeightOneSpectrum

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

theorem toWR_padic_integral (c : Co) : IsIntegral ℤ_[p] (toWR c ℚ_[p]) :=
  ⟨⟨toWR c ℤ_[p], (toWR_map c (algebraMap ℤ_[p] ℚ_[p])).symm⟩⟩

theorem appr_cong (x : ℤ_[p]) (i : ℕ) (hi : i ≤ 6) :
    PadicInt.toZModPow i x = PadicInt.toZModPow i ((x.appr 6 : ℕ) : ℤ_[p]) := by
  have h := PadicInt.appr_spec 6 x
  have hsub : Ideal.span {(p : ℤ_[p]) ^ 6} ≤ Ideal.span {(p : ℤ_[p]) ^ i} :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hi)
  have : x - ↑(x.appr 6) ∈ RingHom.ker (PadicInt.toZModPow (p := p) i) := by
    rw [PadicInt.ker_toZModPow]; exact hsub h
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  exact this

theorem dvd_of_cong (i : ℕ) (z : ℤ) (Z w a : ℤ_[p]) (hφ : PadicInt.toZModPow i Z = (z : ZMod (p ^ i)))
    (hZ : Z = ((p : ℤ_[p]) * w) ^ i * a) : ((p ^ i : ℕ) : ℤ) ∣ z := by
  have h0 : PadicInt.toZModPow i Z = 0 := by
    have : Z ∈ RingHom.ker (PadicInt.toZModPow (p := p) i) := by
      rw [PadicInt.ker_toZModPow, hZ, mul_pow, mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    exact this
  rw [hφ] at h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ i)).1 h0

theorem algebraMap_mk (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : algebraMap ℤ_[p] ℚ_[p] ⟨x, h⟩ = x := rfl

theorem norm_u_ge_one (c : Co) (hc : found p c = searchLen p) (C : VariableChange ℚ_[p])
    (hC : IsIntegral ℤ_[p] (C • toWR c ℚ_[p])) : 1 ≤ ‖(C.u : ℚ_[p])‖ := by
  by_contra hlt
  push Not at hlt
  have hN := toWR_padic_integral (p := p) c
  obtain ⟨hr, hs, ht⟩ := rst_integral _ C hN hC hlt.le
  obtain ⟨V, hV⟩ := hC.integral
  set N := toWR c ℚ_[p] with hNdef
  set X := toWR c ℤ_[p] with hXdef
  let ι := algebraMap ℤ_[p] ℚ_[p]
  have hι : Function.Injective ι := IsFractionRing.injective ℤ_[p] ℚ_[p]
  have hXN : X.map ι = N := toWR_map c ι
  let r₀ : ℤ_[p] := ⟨C.r, hr⟩
  let s₀ : ℤ_[p] := ⟨C.s, hs⟩
  let t₀ : ℤ_[p] := ⟨C.t, ht⟩
  let u₀ : ℤ_[p] := ⟨C.u, hlt.le⟩
  have hu₀ : (p : ℤ_[p]) ∣ u₀ := (PadicInt.norm_lt_one_iff_dvd u₀).1 (by rw [PadicInt.norm_def]; exact hlt)
  obtain ⟨w, hw⟩ := hu₀
  have hVa : ∀ x, ι x = x := fun _ => rfl
  have hCa1 : ι V.a₁ = (C • N).a₁ := by rw [hV]; rfl
  have hCa2 : ι V.a₂ = (C • N).a₂ := by rw [hV]; rfl
  have hCa3 : ι V.a₃ = (C • N).a₃ := by rw [hV]; rfl
  have hCa4 : ι V.a₄ = (C • N).a₄ := by rw [hV]; rfl
  have hCa6 : ι V.a₆ = (C • N).a₆ := by rw [hV]; rfl
  have hu' : ι u₀ = (C.u : ℚ_[p]) := rfl

  have id1 : Q1 X r₀ s₀ t₀ = ((p : ℤ_[p]) * w) ^ 1 * V.a₁ := by
    apply hι
    rw [map_Q1, hXN, map_mul, map_pow, ← hw, hCa1, hu', vc1, pow_one, ← mul_assoc, Units.mul_inv, one_mul]
    rfl
  have id2 : Q2 X r₀ s₀ t₀ = ((p : ℤ_[p]) * w) ^ 2 * V.a₂ := by
    apply hι
    rw [map_Q2, hXN, map_mul, map_pow, ← hw, hCa2, hu', vc2, ← mul_assoc, unit_mul_inv, one_mul]
    rfl
  have id3 : Q3 X r₀ s₀ t₀ = ((p : ℤ_[p]) * w) ^ 3 * V.a₃ := by
    apply hι
    rw [map_Q3, hXN, map_mul, map_pow, ← hw, hCa3, hu', vc3, ← mul_assoc, unit_mul_inv, one_mul]
    rfl
  have id4 : Q4 X r₀ s₀ t₀ = ((p : ℤ_[p]) * w) ^ 4 * V.a₄ := by
    apply hι
    rw [map_Q4, hXN, map_mul, map_pow, ← hw, hCa4, hu', vc4, ← mul_assoc, unit_mul_inv, one_mul]
    rfl
  have id6 : Q6 X r₀ s₀ t₀ = ((p : ℤ_[p]) * w) ^ 6 * V.a₆ := by
    apply hι
    rw [map_Q6, hXN, map_mul, map_pow, ← hw, hCa6, hu', vc6, ← mul_assoc, unit_mul_inv, one_mul]
    rfl

  set r' : ℕ := r₀.appr 6 with hr'
  set s' : ℕ := s₀.appr 6 with hs'
  set t' : ℕ := t₀.appr 6 with ht'
  have hcong : ∀ i, i ≤ 6 → ∀ x : ℤ_[p], PadicInt.toZModPow i x =
      (((x.appr 6 : ℕ) : ℤ) : ZMod (p ^ i)) := by
    intro i hi x
    rw [appr_cong x i hi, map_natCast, Int.cast_natCast]
  have hXφ : ∀ i, X.map (PadicInt.toZModPow (p := p) i) = toWR c (ZMod (p ^ i)) :=
    fun i => toWR_map c _
  have d1 : ((p ^ 1 : ℕ) : ℤ) ∣ P1 c r' s' t' := by
    refine dvd_of_cong 1 _ _ w V.a₁ ?_ id1
    rw [map_Q1, hXφ, hcong 1 (by norm_num), hcong 1 (by norm_num), hcong 1 (by norm_num), Q1_toWR]
  have d2 : ((p ^ 2 : ℕ) : ℤ) ∣ P2 c r' s' t' := by
    refine dvd_of_cong 2 _ _ w V.a₂ ?_ id2
    rw [map_Q2, hXφ, hcong 2 (by norm_num), hcong 2 (by norm_num), hcong 2 (by norm_num), Q2_toWR]
  have d3 : ((p ^ 3 : ℕ) : ℤ) ∣ P3 c r' s' t' := by
    refine dvd_of_cong 3 _ _ w V.a₃ ?_ id3
    rw [map_Q3, hXφ, hcong 3 (by norm_num), hcong 3 (by norm_num), hcong 3 (by norm_num), Q3_toWR]
  have d4 : ((p ^ 4 : ℕ) : ℤ) ∣ P4 c r' s' t' := by
    refine dvd_of_cong 4 _ _ w V.a₄ ?_ id4
    rw [map_Q4, hXφ, hcong 4 (by norm_num), hcong 4 (by norm_num), hcong 4 (by norm_num), Q4_toWR]
  have d6 : ((p ^ 6 : ℕ) : ℤ) ∣ P6 c r' s' t' := by
    refine dvd_of_cong 6 _ _ w V.a₆ ?_ id6
    rw [map_Q6, hXφ, hcong 6 (by norm_num), hcong 6 (by norm_num), hcong 6 (by norm_num), Q6_toWR]
  have hok : okB p c r' s' t' = true :=
    (okB_iff p c _ _ _).2 ⟨by simpa using d1, d2, d3, d4, d6⟩

  have hrl : r' < p ^ 6 := PadicInt.appr_lt _ _
  have hsl : s' < p ^ 6 := PadicInt.appr_lt _ _
  have htl : t' < p ^ 6 := PadicInt.appr_lt _ _
  have hM : 0 < p ^ 6 := pow_pos hp.out.pos 6
  set M := p ^ 6 with hMdef
  have hj1 : (r' + M * (s' + M * t')) % M = r' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrl]
  have hj2 : (r' + M * (s' + M * t')) / M = s' + M * t' := by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hrl, zero_add]
  have hj3 : (s' + M * t') % M = s' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsl]
  have hj4 : (s' + M * t') / M = t' := by
    rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hsl, zero_add]
  have hjlt : r' + M * (s' + M * t') < searchLen p := by
    have e : searchLen p = M * (M * M) := by rw [searchLen, hMdef]; ring
    rw [e]
    have h1 : s' + M * t' + 1 ≤ M * M := by nlinarith
    nlinarith
  have hcond : cond p c (r' + M * (s' + M * t')) = true := by
    rw [cond, rOf, sOf, tOf, ← hMdef, hj1, hj2, hj3, hj4]
    exact hok
  have hall := List.findIdx_eq_length.1 (by simpa [found] using hc) (r' + M * (s' + M * t'))
    (List.mem_range.2 hjlt)
  rw [hcond] at hall
  simp at hall

theorem isMinimal_of_exhausted (c : Co) (hc : found p c = searchLen p) :
    IsMinimal ℤ_[p] (toWR c ℚ_[p]) := by
  have hN := toWR_padic_integral (p := p) c
  refine ⟨⟨by simpa using hN, fun C hC _ => ?_⟩⟩
  have hu := norm_u_ge_one c hc C hC
  have hN1 : IsIntegral ℤ_[p] ((1 : VariableChange ℚ_[p]) • toWR c ℚ_[p]) := by simpa using hN
  rw [← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral ℤ_[p] _ (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral ℤ_[p] _ (hW := hN1), one_smul, variableChange_Δ, map_mul, map_pow]
  have hinv : ‖((C.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p])‖ ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact inv_le_one_of_one_le₀ hu
  have hv : valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
      ((C.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) ≤ 1 := by
    rw [← algebraMap_mk _ hinv]
    exact valuation_le_one _ _
  exact mul_le_of_le_one_left' (pow_le_one' hv 12)

end Padic

end TM1212

end M11

section M12

namespace TM1212

open WeierstrassCurve IsDedekindDomain HeightOneSpectrum

theorem dprod_pos (W : WeierstrassCurve ℚ) : 0 < dprod W := by
  unfold dprod; positivity

theorem den_dvd_dprod (W : WeierstrassCurve ℚ) :
    W.a₁.den ∣ dprod W ∧ W.a₂.den ∣ dprod W ∧ W.a₃.den ∣ dprod W ∧ W.a₄.den ∣ dprod W ∧
      W.a₆.den ∣ dprod W := by
  unfold dprod
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Dvd.intro (W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den) (by ring)
  · exact Dvd.intro (W.a₁.den * W.a₃.den * W.a₄.den * W.a₆.den) (by ring)
  · exact Dvd.intro (W.a₁.den * W.a₂.den * W.a₄.den * W.a₆.den) (by ring)
  · exact Dvd.intro (W.a₁.den * W.a₂.den * W.a₃.den * W.a₆.den) (by ring)
  · exact Dvd.intro_left _ rfl

theorem sc_cast (q : ℚ) (D i : ℕ) (hi : 1 ≤ i) (hd : q.den ∣ D) : ((sc q D i : ℤ) : ℚ) = (D : ℚ) ^ i * q := by
  have hdi : q.den ∣ D ^ i := hd.trans (dvd_pow_self D (by omega))
  unfold sc
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdi (by exact_mod_cast q.den_nz), Nat.cast_pow]
  conv_rhs => rw [← Rat.num_div_den q]
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  field_simp

def dU (W : WeierstrassCurve ℚ) : ℚˣ := Units.mk0 (dprod W : ℚ) (by exact_mod_cast (dprod_pos W).ne')

theorem toWR_intModel (W : WeierstrassCurve ℚ) :
    toWR (intModel W) ℚ = (⟨(dU W)⁻¹, 0, 0, 0⟩ : VariableChange ℚ) • W := by
  obtain ⟨d1, d2, d3, d4, d6⟩ := den_dvd_dprod W
  have hD : (((dU W)⁻¹⁻¹ : ℚˣ) : ℚ) = (dprod W : ℚ) := by simp [dU]
  ext
  · show ((sc W.a₁ (dprod W) 1 : ℤ) : ℚ) = _
    rw [vc1, hD, sc_cast _ _ _ le_rfl d1]; simp [Q1]
  · show ((sc W.a₂ (dprod W) 2 : ℤ) : ℚ) = _
    rw [vc2, hD, sc_cast _ _ _ (by norm_num) d2]; simp [Q2]
  · show ((sc W.a₃ (dprod W) 3 : ℤ) : ℚ) = _
    rw [vc3, hD, sc_cast _ _ _ (by norm_num) d3]; simp [Q3]
  · show ((sc W.a₄ (dprod W) 4 : ℤ) : ℚ) = _
    rw [vc4, hD, sc_cast _ _ _ (by norm_num) d4]; simp [Q4]
  · show ((sc W.a₆ (dprod W) 6 : ℤ) : ℚ) = _
    rw [vc6, hD, sc_cast _ _ _ (by norm_num) d6]; simp [Q6]

theorem disc_intModel_ne (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0) : disc (intModel W) ≠ 0 := by
  have e := congrArg WeierstrassCurve.Δ (toWR_intModel W)
  rw [toWR_Δ, variableChange_Δ] at e
  intro h0
  rw [h0, Int.cast_zero] at e
  exact (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hW) e.symm

theorem minModel_orbit (p : ℕ) (hp : p ≠ 0) (W : WeierstrassCurve ℚ) :
    ∃ C : VariableChange ℚ, toWR (minModel p (intModel W)) ℚ = C • W := by
  obtain ⟨C, hC⟩ := iter_orbit p hp (intModel W) (fuel (intModel W))
  exact ⟨C * _, by rw [minModel, hC, toWR_intModel, mul_smul]⟩

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

theorem unit_of_minimal (N M : WeierstrassCurve ℚ_[p]) (D : VariableChange ℚ_[p]) (hMD : M = D • N)
    (hM : IsMinimal ℤ_[p] M) (hN : IsIntegral ℤ_[p] N) (hΔ : M.Δ ≠ 0) (hu : 1 ≤ ‖(D.u : ℚ_[p])‖) :
    ‖(D.u : ℚ_[p])‖ = 1 := by
  set vp := valuation ℚ_[p] (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) with hvp
  by_contra hne
  have hgt : 1 < ‖(D.u : ℚ_[p])‖ := lt_of_le_of_ne hu (Ne.symm hne)
  have hDN : D⁻¹ • M = N := by rw [hMD, inv_smul_smul]
  have hinvn : ‖((D.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p])‖ < 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt

  have hvinv : vp ((D.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) < 1 := by
    obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] y = ((D.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) :=
      ⟨⟨_, hinvn.le⟩, rfl⟩
    have hy1 : ‖y‖ < 1 := by
      have e : (y : ℚ_[p]) = ((D.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) := hy
      rw [PadicInt.norm_def, e]; exact hinvn
    rw [← hy, hvp, valuation_lt_one_iff_mem]
    show y ∈ IsLocalRing.maximalIdeal ℤ_[p]
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    exact hy1
  have hprod : vp (D.u : ℚ_[p]) * vp ((D.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hvgt : 1 < vp (D.u : ℚ_[p]) := by
    by_contra hle
    push Not at hle
    have : vp (D.u : ℚ_[p]) * vp ((D.u⁻¹ : (ℚ_[p])ˣ) : ℚ_[p]) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hle) hvinv
    rw [hprod] at this
    exact lt_irrefl _ this

  have hNint : IsIntegral ℤ_[p] (D⁻¹ • M) := by rw [hDN]; exact hN
  have hMint : IsIntegral ℤ_[p] ((1 : VariableChange ℚ_[p]) • M) := hM.val_Δ_maximal.1
  have hΔN : (D⁻¹ • M).Δ = (D.u : ℚ_[p]) ^ 12 * M.Δ := by
    rw [variableChange_Δ]
    simp [VariableChange.inv_def]
  have hvΔ : vp M.Δ ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]; exact hΔ
  have key := hM.val_Δ_maximal.2 hNint
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral ℤ_[p] _ (hW := hNint),
    valuation_Δ_aux_eq_of_isIntegral ℤ_[p] _ (hW := hMint), one_smul, hΔN, map_mul, map_pow] at key
  have h12 : 1 < vp (D.u : ℚ_[p]) ^ 12 := one_lt_pow' hvgt (by norm_num)
  have hle1 : vp M.Δ ≤ vp (D.u : ℚ_[p]) ^ 12 * vp M.Δ := le_mul_of_one_le_left' h12.le
  have hle2 := key hle1

  have : vp (D.u : ℚ_[p]) ^ 12 ≤ 1 := by
    have h3 := mul_le_mul_left hle2 (vp M.Δ)⁻¹
    rw [mul_assoc, mul_inv_cancel₀ hvΔ, mul_one] at h3
    exact h3
  exact absurd h12 (not_lt.2 this)

end Padic

end TM1212

end M12

section M13

namespace TM1212

open WeierstrassCurve

section Padic

variable {p : ℕ} [hp : Fact p.Prime]

theorem reduction_count (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0) (m : Co) (hm : found p m = searchLen p)
    (C : VariableChange ℚ) (hC : toWR m ℚ = C • W) :
    OMA.S_mo_376258.affineCount (OMA.S_mo_376258.reductionAt W p) = count p m ∧
      ((OMA.S_mo_376258.reductionAt W p).Δ = 0 ↔ p ∣ (disc m).natAbs) := by
  set φ := algebraMap ℚ ℚ_[p] with hφ
  set W' := W.map φ with hW'
  set N := toWR m ℚ_[p] with hNdef
  have hN : N = (C.map φ) • W' := by rw [hNdef, ← toWR_map m φ, hC, map_variableChange]
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : VariableChange ℚ_[p], W'.minimal ℤ_[p] = C₀ • W' := ⟨_, rfl⟩
  set M := W'.minimal ℤ_[p] with hMdef
  set D := C₀ * (C.map φ)⁻¹ with hD
  have hMD : M = D • N := by rw [hC₀, hN, hD, mul_smul, inv_smul_smul]
  have hMmin : IsMinimal ℤ_[p] M := inferInstance
  have hMint : IsIntegral ℤ_[p] M := inferInstance
  have hNint := toWR_padic_integral (p := p) m
  have hu1 : 1 ≤ ‖(D.u : ℚ_[p])‖ := norm_u_ge_one m hm D (by rw [← hMD]; exact hMint)
  have hΔM : M.Δ ≠ 0 := by
    rw [hC₀, variableChange_Δ, hW', map_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) ((map_ne_zero φ).2 hW)
  have hu : ‖(D.u : ℚ_[p])‖ = 1 := unit_of_minimal N M D hMD hMmin hNint hΔM hu1
  obtain ⟨hr, hs, ht⟩ := rst_integral N D hNint (by rw [← hMD]; exact hMint) hu.le
  obtain ⟨r₀, hr₀⟩ : ∃ y : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] y = D.r := ⟨⟨_, hr⟩, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ y : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] y = D.s := ⟨⟨_, hs⟩, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ y : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] y = D.t := ⟨⟨_, ht⟩, rfl⟩
  set DR : VariableChange ℤ_[p] := ⟨PadicInt.mkUnits hu, r₀, s₀, t₀⟩ with hDR
  have hDRmap : DR.map (algebraMap ℤ_[p] ℚ_[p]) = D := by
    rcases D with ⟨u, r, s, t⟩
    simp only [VariableChange.map, hDR] at *
    congr 1
    · exact Units.ext rfl
  set X := toWR m ℤ_[p] with hX
  have hXN : X.map (algebraMap ℤ_[p] ℚ_[p]) = N := toWR_map m _
  have hint : integralModel ℤ_[p] M = DR • X := by
    refine map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p]) ?_
    show (integralModel ℤ_[p] M).baseChange ℚ_[p] = (DR • X).map (algebraMap ℤ_[p] ℚ_[p])
    rw [baseChange_integralModel_eq, ← map_variableChange, hDRmap, hXN, hMD]
  have hred : OMA.S_mo_376258.reductionAt W p =
      (DR.map (IsLocalRing.residue ℤ_[p])) • toWR m (IsLocalRing.ResidueField ℤ_[p]) := by
    show (integralModel ℤ_[p] M).map (IsLocalRing.residue ℤ_[p]) = _
    rw [hint, ← map_variableChange, toWR_map]
  refine ⟨?_, ?_⟩
  · have e1 := card_map_ringEquiv (PadicInt.residueField (p := p)) (toWR m (IsLocalRing.ResidueField ℤ_[p]))
    rw [toWR_map] at e1
    rw [hred, OMA.S_mo_376258.affineCount, card_variableChange, ← e1, count_eq_card]
    rfl
  · rw [hred, variableChange_Δ, toWR_Δ]
    constructor
    · intro h
      have h' : ((disc m : ℤ) : IsLocalRing.ResidueField ℤ_[p]) = 0 := by
        rcases mul_eq_zero.1 h with h1 | h1
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h1) (Units.ne_zero _)
        · exact h1
      have h'' := congrArg (PadicInt.residueField (p := p)) h'
      rw [map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h''
      exact Int.natCast_dvd.1 h''
    · intro h
      have h1 : ((disc m : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natCast_dvd.2 h)
      have h2 : ((disc m : ℤ) : IsLocalRing.ResidueField ℤ_[p]) = 0 := by
        apply (PadicInt.residueField (p := p)).injective
        rw [map_intCast, map_zero, h1]
      rw [h2, mul_zero]

end Padic

theorem tr_eq (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    tr p (intModel W) = OMA.S_mo_376258.traceAt W p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨C, hC⟩ := minModel_orbit p (by omega) W
  have hm := exhausted_minModel p hp2 (intModel W) (disc_intModel_ne W hW)
  obtain ⟨h1, -⟩ := reduction_count W hW _ hm C hC
  rw [tr, OMA.S_mo_376258.traceAt, h1]

theorem eps_eq (W : WeierstrassCurve ℚ) (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    eps p (intModel W) = OMA.S_mo_376258.localCorrection W p := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨C, hC⟩ := minModel_orbit p (by omega) W
  have hm := exhausted_minModel p hp2 (intModel W) (disc_intModel_ne W hW)
  obtain ⟨-, h2⟩ := reduction_count W hW _ hm C hC
  unfold eps OMA.S_mo_376258.localCorrection
  by_cases hd : p ∣ (disc (minModel p (intModel W))).natAbs
  · rw [if_pos hd, if_pos (h2.2 hd)]
  · rw [if_neg hd, if_neg (fun h => hd (h2.1 h))]

end TM1212

end M13

section M14

namespace TM1212

open Encodable Primrec

theorem encode_intSum (z : ℤ) : encode (Equiv.intEquivNatSumNat z) = encode z := by
  cases z with
  | ofNat n =>
    change 2 * n = Equiv.natSumNatEquivNat (Sum.inl n)
    simp
  | negSucc n =>
    change 2 * n + 1 = Equiv.natSumNatEquivNat (Sum.inr n)
    simp

theorem primrec_intSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (encode_intSum z).symm)

theorem primrec_intSum_symm : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [← encode_intSum, Equiv.apply_symm_apply])

def toNN (z : ℤ) : ℕ × ℕ := (z.toNat, (-z).toNat)

theorem toNN_eq (z : ℤ) :
    toNN z = Sum.casesOn (Equiv.intEquivNatSumNat z) (fun a => (a, 0)) (fun b => (0, b + 1)) := by
  cases z with
  | ofNat n =>
    change ((Int.ofNat n).toNat, (-(Int.ofNat n)).toNat) = (n, 0)
    simp
  | negSucc n =>
    change ((Int.negSucc n).toNat, (-(Int.negSucc n)).toNat) = (0, n + 1)
    simp [Int.neg_negSucc]

theorem primrec_toNN : Primrec toNN :=
  (Primrec.sumCasesOn primrec_intSum (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂).of_eq
    fun z => (toNN_eq z).symm

theorem ofNN_eq (a b : ℕ) :
    ((a : ℤ) - b) = Equiv.intEquivNatSumNat.symm (if b ≤ a then Sum.inl (a - b) else Sum.inr (b - a - 1)) := by
  split_ifs with h
  · change ((a : ℤ) - b) = Int.ofNat (a - b)
    rw [Int.ofNat_eq_natCast]; omega
  · change ((a : ℤ) - b) = Int.negSucc (b - a - 1)
    rw [Int.negSucc_eq]; omega

theorem primrec_ofNN : Primrec₂ fun a b : ℕ => ((a : ℤ) - b) :=
  (primrec_intSum_symm.comp (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.sumInr.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
      (Primrec.const 1))))).of_eq fun x => (ofNN_eq x.1 x.2).symm

theorem toNN_spec (z : ℤ) : ((toNN z).1 : ℤ) - (toNN z).2 = z := by
  simp only [toNN]; omega

theorem int_natCast : Primrec fun n : ℕ => (n : ℤ) :=
  (primrec_ofNN.comp Primrec.id (Primrec.const 0)).of_eq fun n => by simp

theorem int_add : Primrec₂ fun a b : ℤ => a + b :=
  (primrec_ofNN.comp
    (Primrec.nat_add.comp (Primrec.fst.comp (primrec_toNN.comp Primrec.fst))
      (Primrec.fst.comp (primrec_toNN.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.snd.comp (primrec_toNN.comp Primrec.fst))
      (Primrec.snd.comp (primrec_toNN.comp Primrec.snd)))).of_eq fun x => by
    have h1 := toNN_spec x.1
    have h2 := toNN_spec x.2
    push_cast; omega

theorem int_neg : Primrec fun a : ℤ => -a :=
  (primrec_ofNN.comp (Primrec.snd.comp primrec_toNN) (Primrec.fst.comp primrec_toNN)).of_eq fun z => by
    have h1 := toNN_spec z
    omega

theorem int_sub : Primrec₂ fun a b : ℤ => a - b :=
  (int_add.comp Primrec.fst (int_neg.comp Primrec.snd)).of_eq fun x => by ring

theorem int_mul : Primrec₂ fun a b : ℤ => a * b :=
  (primrec_ofNN.comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp (primrec_toNN.comp Primrec.fst))
        (Primrec.fst.comp (primrec_toNN.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.snd.comp (primrec_toNN.comp Primrec.fst))
        (Primrec.snd.comp (primrec_toNN.comp Primrec.snd))))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp (primrec_toNN.comp Primrec.fst))
        (Primrec.snd.comp (primrec_toNN.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.snd.comp (primrec_toNN.comp Primrec.fst))
        (Primrec.fst.comp (primrec_toNN.comp Primrec.snd))))).of_eq fun x => by
    have h1 := toNN_spec x.1
    have h2 := toNN_spec x.2
    set a := (toNN x.1).1
    set b := (toNN x.1).2
    set c := (toNN x.2).1
    set d := (toNN x.2).2
    rw [← h1, ← h2]; push_cast; ring

theorem int_natAbs : Primrec fun a : ℤ => a.natAbs :=
  (Primrec.nat_add.comp (Primrec.fst.comp primrec_toNN) (Primrec.snd.comp primrec_toNN)).of_eq fun z => by
    simp only [toNN]; omega

theorem int_neg_pred : PrimrecPred fun a : ℤ => a < 0 :=
  (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp primrec_toNN)).of_eq fun z => by
    simp only [toNN]; omega

theorem int_lt : PrimrecRel fun a b : ℤ => a < b :=
  (int_neg_pred.comp int_sub).of_eq fun x => by simp only [sub_neg]

theorem iterate_mul_eq {M : Type*} [Monoid M] (z : M) (n : ℕ) : (fun x => x * z)^[n] 1 = z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]

theorem int_pow : Primrec₂ fun (a : ℤ) (n : ℕ) => a ^ n :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const (1 : ℤ))
    (int_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂).of_eq fun x => iterate_mul_eq x.1 x.2

theorem nat_pow : Primrec₂ fun (a n : ℕ) => a ^ n :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const (1 : ℕ))
    (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂).of_eq fun x =>
    iterate_mul_eq x.1 x.2

end TM1212

end M14

section M15

namespace TM1212

open Primrec

inductive PE where
  | v (i : ℕ)
  | k (z : ℤ)
  | add (a b : PE)
  | sub (a b : PE)
  | mul (a b : PE)
  | pow (a : PE) (n : ℕ)

def PE.ev (l : List ℤ) : PE → ℤ
  | .v i => l.getD i 0
  | .k z => z
  | .add a b => a.ev l + b.ev l
  | .sub a b => a.ev l - b.ev l
  | .mul a b => a.ev l * b.ev l
  | .pow a n => a.ev l ^ n

theorem PE.primrec (e : PE) : Primrec fun l : List ℤ => e.ev l := by
  induction e with
  | v i => exact ((Primrec.list_getD 0).comp Primrec.id (Primrec.const i)).of_eq fun _ => rfl
  | k z => exact (Primrec.const z).of_eq fun _ => rfl
  | add a b ha hb => exact (int_add.comp ha hb).of_eq fun _ => rfl
  | sub a b ha hb => exact (int_sub.comp ha hb).of_eq fun _ => rfl
  | mul a b ha hb => exact (int_mul.comp ha hb).of_eq fun _ => rfl
  | pow a n ha => exact (int_pow.comp ha (Primrec.const n)).of_eq fun _ => rfl

def coList (c : Co) : List ℤ := [c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2]

theorem primrec_coList : Primrec coList :=
  Primrec.list_cons.comp Primrec.fst <|
    Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) <|
      Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) <|
        Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) <|
          Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) <|
            Primrec.const []

def argList (x : Co × ℤ × ℤ × ℤ) : List ℤ := coList x.1 ++ [x.2.1, x.2.2.1, x.2.2.2]

theorem primrec_argList : Primrec argList :=
  Primrec.list_append.comp (primrec_coList.comp Primrec.fst) <|
    Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) <|
      Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) <|
        Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) <|
          Primrec.const []

def eP1 : PE := .add (.v 0) (.mul (.k 2) (.v 6))
def eP2 : PE := .sub (.add (.sub (.v 1) (.mul (.v 6) (.v 0))) (.mul (.k 3) (.v 5))) (.pow (.v 6) 2)
def eP3 : PE := .add (.add (.v 2) (.mul (.v 5) (.v 0))) (.mul (.k 2) (.v 7))
def eP4 : PE :=
  .sub (.add (.sub (.add (.sub (.v 3) (.mul (.v 6) (.v 2))) (.mul (.mul (.k 2) (.v 5)) (.v 1)))
    (.mul (.add (.v 7) (.mul (.v 5) (.v 6))) (.v 0))) (.mul (.k 3) (.pow (.v 5) 2)))
    (.mul (.mul (.k 2) (.v 6)) (.v 7))
def eP6 : PE :=
  .sub (.sub (.sub (.add (.add (.add (.v 4) (.mul (.v 5) (.v 3))) (.mul (.pow (.v 5) 2) (.v 1)))
    (.pow (.v 5) 3)) (.mul (.v 7) (.v 2))) (.pow (.v 7) 2)) (.mul (.mul (.v 5) (.v 7)) (.v 0))

theorem primrec_P1 : Primrec fun x : Co × ℤ × ℤ × ℤ => P1 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((PE.primrec eP1).comp primrec_argList).of_eq fun _ => rfl
theorem primrec_P2 : Primrec fun x : Co × ℤ × ℤ × ℤ => P2 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((PE.primrec eP2).comp primrec_argList).of_eq fun _ => rfl
theorem primrec_P3 : Primrec fun x : Co × ℤ × ℤ × ℤ => P3 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((PE.primrec eP3).comp primrec_argList).of_eq fun _ => rfl
theorem primrec_P4 : Primrec fun x : Co × ℤ × ℤ × ℤ => P4 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((PE.primrec eP4).comp primrec_argList).of_eq fun _ => rfl
theorem primrec_P6 : Primrec fun x : Co × ℤ × ℤ × ℤ => P6 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((PE.primrec eP6).comp primrec_argList).of_eq fun _ => rfl

def eDisc : PE :=
  .add (.sub (.sub (.mul (.sub (.k 0) (.pow (.add (.pow (.v 0) 2) (.mul (.k 4) (.v 1))) 2))
      (.sub (.add (.sub (.add (.mul (.pow (.v 0) 2) (.v 4)) (.mul (.mul (.k 4) (.v 1)) (.v 4)))
        (.mul (.mul (.v 0) (.v 2)) (.v 3))) (.mul (.v 1) (.pow (.v 2) 2))) (.pow (.v 3) 2)))
    (.mul (.k 8) (.pow (.add (.mul (.k 2) (.v 3)) (.mul (.v 0) (.v 2))) 3)))
    (.mul (.k 27) (.pow (.add (.pow (.v 2) 2) (.mul (.k 4) (.v 4))) 2)))
    (.mul (.mul (.mul (.k 9) (.add (.pow (.v 0) 2) (.mul (.k 4) (.v 1))))
      (.add (.mul (.k 2) (.v 3)) (.mul (.v 0) (.v 2)))) (.add (.pow (.v 2) 2) (.mul (.k 4) (.v 4))))

theorem primrec_disc : Primrec disc :=
  ((PE.primrec eDisc).comp primrec_coList).of_eq fun c => by
    simp only [PE.ev, eDisc, coList, disc, List.getD_cons_zero, List.getD_cons_succ]
    ring

def eF : PE :=
  .sub (.add (.add (.pow (.v 6) 2) (.mul (.mul (.v 0) (.v 5)) (.v 6))) (.mul (.v 2) (.v 6)))
    (.add (.add (.add (.pow (.v 5) 3) (.mul (.v 1) (.pow (.v 5) 2))) (.mul (.v 3) (.v 5))) (.v 4))

theorem primrec_F : Primrec fun x : Co × ℤ × ℤ => F x.1 x.2.1 x.2.2 :=
  ((PE.primrec eF).comp (Primrec.list_append.comp (primrec_coList.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))))).of_eq fun _ => rfl

theorem nat_dvd : PrimrecRel fun a b : ℕ => a ∣ b :=
  (PrimrecRel.comp Primrec.eq (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).of_eq
    fun x => (Nat.dvd_iff_mod_eq_zero ..).symm

theorem primrec_dvdB : Primrec₂ dvdB :=
  (PrimrecPred.decide (PrimrecRel.comp Primrec.eq
    (Primrec.nat_mod.comp (int_natAbs.comp Primrec.snd) Primrec.fst) (Primrec.const 0))).of_eq
    fun _ => rfl

theorem primrec_okB :
    Primrec fun x : ℕ × Co × ℤ × ℤ × ℤ => okB x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hA : Primrec fun x : ℕ × Co × ℤ × ℤ × ℤ => x.2 := Primrec.snd
  have h1 := primrec_dvdB.comp Primrec.fst (primrec_P1.comp hA)
  have h2 := primrec_dvdB.comp (nat_pow.comp Primrec.fst (Primrec.const 2)) (primrec_P2.comp hA)
  have h3 := primrec_dvdB.comp (nat_pow.comp Primrec.fst (Primrec.const 3)) (primrec_P3.comp hA)
  have h4 := primrec_dvdB.comp (nat_pow.comp Primrec.fst (Primrec.const 4)) (primrec_P4.comp hA)
  have h6 := primrec_dvdB.comp (nat_pow.comp Primrec.fst (Primrec.const 6)) (primrec_P6.comp hA)
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h6).of_eq
    fun _ => rfl

theorem primrec_qdiv : Primrec₂ qdiv :=
  Primrec.ite (int_neg_pred.comp Primrec.fst)
    (int_neg.comp (int_natCast.comp (Primrec.nat_div.comp (int_natAbs.comp Primrec.fst) Primrec.snd)))
    (int_natCast.comp (Primrec.nat_div.comp (int_natAbs.comp Primrec.fst) Primrec.snd))

theorem primrec_searchLen : Primrec searchLen :=
  (nat_pow.comp Primrec.id (Primrec.const 18)).of_eq fun _ => rfl

theorem primrec_rOf : Primrec₂ rOf :=
  (int_natCast.comp (Primrec.nat_mod.comp Primrec.snd (nat_pow.comp Primrec.fst (Primrec.const 6)))).of_eq
    fun _ => rfl

theorem primrec_sOf : Primrec₂ sOf :=
  (int_natCast.comp (Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.snd (nat_pow.comp Primrec.fst (Primrec.const 6)))
    (nat_pow.comp Primrec.fst (Primrec.const 6)))).of_eq fun _ => rfl

theorem primrec_tOf : Primrec₂ tOf :=
  (int_natCast.comp (Primrec.nat_div.comp
    (Primrec.nat_div.comp Primrec.snd (nat_pow.comp Primrec.fst (Primrec.const 6)))
    (nat_pow.comp Primrec.fst (Primrec.const 6)))).of_eq fun _ => rfl

theorem primrec_cond : Primrec₂ fun (a : ℕ × Co) (j : ℕ) => cond a.1 a.2 j :=
  (primrec_okB.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (primrec_rOf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.pair (primrec_sOf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (primrec_tOf.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))))).of_eq fun _ => rfl

theorem primrec_found : Primrec₂ found :=
  (Primrec.list_findIdx (Primrec.list_range.comp (primrec_searchLen.comp Primrec.fst)) primrec_cond).of_eq
    fun _ => rfl

theorem primrec_newC :
    Primrec fun x : ℕ × Co × ℤ × ℤ × ℤ => newC x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hA : Primrec fun x : ℕ × Co × ℤ × ℤ × ℤ => x.2 := Primrec.snd
  have h1 := primrec_qdiv.comp (primrec_P1.comp hA) Primrec.fst
  have h2 := primrec_qdiv.comp (primrec_P2.comp hA) (nat_pow.comp Primrec.fst (Primrec.const 2))
  have h3 := primrec_qdiv.comp (primrec_P3.comp hA) (nat_pow.comp Primrec.fst (Primrec.const 3))
  have h4 := primrec_qdiv.comp (primrec_P4.comp hA) (nat_pow.comp Primrec.fst (Primrec.const 4))
  have h6 := primrec_qdiv.comp (primrec_P6.comp hA) (nat_pow.comp Primrec.fst (Primrec.const 6))
  exact (Primrec.pair h1 (Primrec.pair h2 (Primrec.pair h3 (Primrec.pair h4 h6)))).of_eq fun _ => rfl

theorem primrec_step : Primrec₂ step := by
  have hj : Primrec fun a : ℕ × Co => found a.1 a.2 := primrec_found
  have hnew : Primrec fun a : ℕ × Co =>
      newC a.1 a.2 (rOf a.1 (found a.1 a.2)) (sOf a.1 (found a.1 a.2)) (tOf a.1 (found a.1 a.2)) :=
    primrec_newC.comp (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd
      (Primrec.pair (primrec_rOf.comp Primrec.fst hj)
        (Primrec.pair (primrec_sOf.comp Primrec.fst hj) (primrec_tOf.comp Primrec.fst hj)))))
  exact (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hj (primrec_searchLen.comp Primrec.fst)) hnew
    Primrec.snd).of_eq fun _ => rfl

theorem primrec_fuel : Primrec fuel :=
  (Primrec.succ.comp (int_natAbs.comp primrec_disc)).of_eq fun _ => rfl

theorem primrec_minModel : Primrec₂ minModel :=
  (Primrec.nat_iterate (primrec_fuel.comp Primrec.snd) Primrec.snd
    (primrec_step.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun _ => rfl

theorem list_sum_nat {α : Type} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun a => (f a).sum :=
  (Primrec.list_foldr hf (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun a => (List.sum_eq_foldr).symm

theorem list_prod_int {α : Type} [Primcodable α] {f : α → List ℤ} (hf : Primrec f) :
    Primrec fun a => (f a).prod :=
  (Primrec.list_foldr hf (Primrec.const 1)
    (int_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun a => (List.prod_eq_foldr).symm

def castR (p : ℕ) : List ℤ := do
  let a ← List.range p
  pure (a : ℤ)

theorem primrec_castR : Primrec castR :=
  (Primrec.list_flatMap Primrec.list_range
    (Primrec.list_cons.comp (int_natCast.comp Primrec.snd) (Primrec.const [])).to₂).of_eq fun _ => rfl

theorem primrec_count : Primrec₂ count := by
  have hc : Primrec fun x : ((ℕ × Co) × ℤ) × ℤ => x.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hx : Primrec fun x : ((ℕ × Co) × ℤ) × ℤ => x.1.2 := Primrec.snd.comp Primrec.fst
  have hp : Primrec fun x : ((ℕ × Co) × ℤ) × ℤ => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hFx : Primrec fun x : ((ℕ × Co) × ℤ) × ℤ => F x.1.1.2 x.1.2 x.2 :=
    (primrec_F.comp (Primrec.pair hc (Primrec.pair hx Primrec.snd))).of_eq fun _ => rfl
  have hdv : PrimrecPred fun x : ((ℕ × Co) × ℤ) × ℤ => x.1.1.1 ∣ (F x.1.1.2 x.1.2 x.2).natAbs :=
    PrimrecRel.comp nat_dvd hp (int_natAbs.comp hFx)
  have hind : Primrec₂ fun (a : (ℕ × Co) × ℤ) (y : ℤ) =>
      if a.1.1 ∣ (F a.1.2 a.2 y).natAbs then 1 else 0 :=
    Primrec.ite hdv (Primrec.const 1) (Primrec.const 0)
  have hr1 : Primrec fun a : (ℕ × Co) × ℤ => castR a.1.1 := primrec_castR.comp (Primrec.fst.comp Primrec.fst)
  have hinner : Primrec₂ fun (a : ℕ × Co) (x : ℤ) =>
      ((castR a.1).map fun y => if a.1 ∣ (F a.2 x y).natAbs then 1 else 0).sum :=
    list_sum_nat (Primrec.list_map hr1 hind)
  have hr0 : Primrec fun a : ℕ × Co => castR a.1 := primrec_castR.comp Primrec.fst
  exact (list_sum_nat (Primrec.list_map hr0 hinner)).of_eq fun _ => rfl

theorem primrec_tr : Primrec₂ tr :=
  (int_sub.comp (int_natCast.comp Primrec.fst)
    (int_natCast.comp (primrec_count.comp Primrec.fst primrec_minModel))).of_eq fun _ => rfl

theorem primrec_eps : Primrec₂ eps :=
  (Primrec.ite (PrimrecRel.comp nat_dvd Primrec.fst (int_natAbs.comp (primrec_disc.comp primrec_minModel)))
    (Primrec.const 0) (int_natCast.comp Primrec.fst)).of_eq fun _ => rfl

theorem primrec_bpair : Primrec fun x : (ℤ × ℤ) × ℕ => bpair x.1.1 x.1.2 x.2 :=
  (Primrec.nat_iterate Primrec.snd (Primrec.pair (Primrec.const 1) (Primrec.fst.comp Primrec.fst))
    (Primrec.pair (Primrec.snd.comp Primrec.snd)
      (int_sub.comp (int_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
        (int_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))).to₂).of_eq fun _ => rfl

theorem primrec_bval : Primrec fun x : (ℕ × Co) × ℕ => bval x.1.1 x.1.2 x.2 :=
  (Primrec.fst.comp (primrec_bpair.comp (Primrec.pair
    (Primrec.pair (primrec_tr.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (primrec_eps.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))) Primrec.snd))).of_eq
    fun _ => rfl

theorem primrec_mult : Primrec₂ mult :=
  (Primrec.nat_findGreatest (p := fun (x : ℕ × ℕ) (k : ℕ) => x.1 ^ k ∣ x.2) Primrec.snd
    (PrimrecRel.comp nat_dvd (nat_pow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.snd.comp Primrec.fst))).of_eq fun _ => rfl

theorem prime_iff_forall (p : ℕ) : p.Prime ↔ 2 ≤ p ∧ ∀ m < p, ¬ (2 ≤ m ∧ m ∣ p) := by
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hm' => ?_⟩
    have := h m hm hm'.2
    omega
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmd => ?_⟩
    by_contra hne
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · interval_cases m
      · rw [Nat.zero_dvd] at hmd; omega
      · exact hne rfl
    · exact h m hm ⟨hge, hmd⟩

theorem nat_prime : PrimrecPred Nat.Prime := by
  have hR : PrimrecRel fun m p : ℕ => ¬ (2 ≤ m ∧ m ∣ p) :=
    PrimrecPred.not (PrimrecPred.and (PrimrecRel.comp Primrec.nat_le (Primrec.const 2) Primrec.fst)
      (PrimrecRel.comp nat_dvd Primrec.fst Primrec.snd))
  have hall : PrimrecPred fun p : ℕ => ∀ m < p, ¬ (2 ≤ m ∧ m ∣ p) :=
    PrimrecRel.comp (PrimrecRel.forall_lt hR) Primrec.id Primrec.id
  exact (PrimrecPred.and (PrimrecRel.comp Primrec.nat_le (Primrec.const 2) Primrec.id) hall).of_eq
    fun p => (prime_iff_forall p).symm

theorem primrec_aval : Primrec₂ aval := by
  have hcond : PrimrecPred fun x : (Co × ℕ) × ℕ => x.2.Prime ∧ x.2 ∣ x.1.2 :=
    PrimrecPred.and (nat_prime.comp Primrec.snd) (PrimrecRel.comp nat_dvd Primrec.snd
      (Primrec.snd.comp Primrec.fst))
  have hpc : Primrec fun x : (Co × ℕ) × ℕ => (x.2, x.1.1) :=
    Primrec.pair Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hm : Primrec fun x : (Co × ℕ) × ℕ => mult x.2 x.1.2 :=
    (primrec_mult.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).of_eq fun _ => rfl
  have hb : Primrec fun x : (Co × ℕ) × ℕ => bval x.2 x.1.1 (mult x.2 x.1.2) :=
    (primrec_bval.comp (Primrec.pair hpc hm)).of_eq fun _ => rfl
  have hterm : Primrec₂ fun (a : Co × ℕ) (p : ℕ) =>
      if p.Prime ∧ p ∣ a.2 then bval p a.1 (mult p a.2) else 1 :=
    Primrec.ite hcond hb (Primrec.const 1)
  have hr : Primrec fun a : Co × ℕ => List.range (a.2 + 1) := Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)
  have hprod : Primrec fun a : Co × ℕ =>
      ((List.range (a.2 + 1)).map fun p => if p.Prime ∧ p ∣ a.2 then bval p a.1 (mult p a.2) else 1).prod :=
    list_prod_int (Primrec.list_map hr hterm)
  have hz : PrimrecPred fun a : Co × ℕ => a.2 = 0 := PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)
  exact (Primrec.ite hz (Primrec.const 0) hprod).of_eq fun _ => rfl

end TM1212

end M15

section M16

namespace TM1212

open Primrec OMA.S_mo_376258

def bitsVal (l : List Bool) : ℕ := l.foldr (fun b acc => 2 * acc + b.toNat) 0

def lenU (l : List Bool) : ℕ := (l.takeWhile fun b => b).length

def rdNat (l : List Bool) : ℕ × List Bool :=
  (bitsVal ((l.drop (lenU l + 1)).take (lenU l)), (l.drop (lenU l + 1)).drop (lenU l))

def rdInt (l : List Bool) : (Bool × ℕ) × List Bool :=
  ((l.headI, (rdNat l.tail).1), (rdNat l.tail).2)

def rdRat (l : List Bool) : (Bool × ℕ × ℕ) × List Bool :=
  (((rdInt l).1.1, (rdInt l).1.2, (rdNat (rdInt l).2).1), (rdNat (rdInt l).2).2)

def rdStep (s : List (Bool × ℕ × ℕ) × List Bool) : List (Bool × ℕ × ℕ) × List Bool :=
  (s.1 ++ [(rdRat s.2).1], (rdRat s.2).2)

def parse (l : List Bool) : List (Bool × ℕ × ℕ) × ℕ :=
  ((rdStep^[5] ([], l)).1, (rdNat (rdStep^[5] ([], l)).2).1)

def tnum (t : Bool × ℕ × ℕ) : ℤ := if t.1 then -(t.2.1 : ℤ) else (t.2.1 : ℤ)

def tget (ts : List (Bool × ℕ × ℕ)) (i : ℕ) : Bool × ℕ × ℕ := ts.getD i (false, 0, 1)

def dprodT (ts : List (Bool × ℕ × ℕ)) : ℕ :=
  (tget ts 0).2.2 * (tget ts 1).2.2 * (tget ts 2).2.2 * (tget ts 3).2.2 * (tget ts 4).2.2

def scT (t : Bool × ℕ × ℕ) (D i : ℕ) : ℤ := tnum t * ((D ^ i / t.2.2 : ℕ) : ℤ)

def intModelT (ts : List (Bool × ℕ × ℕ)) : Co :=
  (scT (tget ts 0) (dprodT ts) 1, scT (tget ts 1) (dprodT ts) 2, scT (tget ts 2) (dprodT ts) 3,
    scT (tget ts 3) (dprodT ts) 4, scT (tget ts 4) (dprodT ts) 6)

def G (l : List Bool) : List Bool := encodeInt (aval (intModelT (parse l).1) (parse l).2)

theorem bitsVal_map (L : List ℕ) (hL : ∀ d ∈ L, d < 2) :
    bitsVal (L.map fun b => b == 1) = Nat.ofDigits 2 L := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    have hd : d < 2 := hL d (by simp)
    have ih' := ih fun e he => hL e (by simp [he])
    simp only [List.map_cons, bitsVal, List.foldr_cons] at ih' ⊢
    rw [ih', Nat.ofDigits_cons]
    interval_cases d <;> simp <;> ring

theorem bitsVal_digits (n : ℕ) : bitsVal ((Nat.digits 2 n).map fun b => b == 1) = n := by
  rw [bitsVal_map _ fun d hd => Nat.digits_lt_base (by norm_num) hd, Nat.ofDigits_digits]

theorem takeWhile_replicate_true (L : ℕ) (m : List Bool) :
    (List.replicate L true ++ false :: m).takeWhile (fun b => b) = List.replicate L true := by
  induction L with
  | zero => simp
  | succ L ih => simp [List.replicate_succ, ih]

theorem rdNat_encodeNat (n : ℕ) (rest : List Bool) : rdNat (encodeNat n ++ rest) = (n, rest) := by
  set bits := (Nat.digits 2 n).map fun b => b == 1 with hbits
  have he : encodeNat n ++ rest = List.replicate bits.length true ++ false :: (bits ++ rest) := by
    simp [encodeNat, hbits]
  have hlen : lenU (encodeNat n ++ rest) = bits.length := by
    rw [lenU, he, takeWhile_replicate_true, List.length_replicate]
  have hdrop : (encodeNat n ++ rest).drop (bits.length + 1) = bits ++ rest := by
    rw [he]
    have : bits.length + 1 = (List.replicate bits.length true).length + 1 := by simp
    rw [this, ← List.drop_drop, List.drop_left]
    rfl
  rw [rdNat, hlen, hdrop, List.take_left, List.drop_left, hbits, bitsVal_digits]

theorem rdNat_encodeNat' (n : ℕ) : rdNat (encodeNat n) = (n, []) := by
  simpa using rdNat_encodeNat n []

theorem rdInt_encodeInt (z : ℤ) (rest : List Bool) :
    rdInt (encodeInt z ++ rest) = ((decide (z < 0), z.natAbs), rest) := by
  simp only [rdInt, encodeInt, List.cons_append, List.headI_cons, List.tail_cons, rdNat_encodeNat]

theorem rdRat_encodeRat (q : ℚ) (rest : List Bool) :
    rdRat (encodeRat q ++ rest) = ((decide (q.num < 0), q.num.natAbs, q.den), rest) := by
  simp only [rdRat, encodeRat, List.append_assoc, rdInt_encodeInt, rdNat_encodeNat]

def tri (q : ℚ) : Bool × ℕ × ℕ := (decide (q.num < 0), q.num.natAbs, q.den)

theorem parse_encodeInput (x : Input) :
    parse (encodeInput x) = ([tri x.1.a₁, tri x.1.a₂, tri x.1.a₃, tri x.1.a₄, tri x.1.a₆], x.2) := by
  have he : encodeInput x = encodeRat x.1.a₁ ++ (encodeRat x.1.a₂ ++ (encodeRat x.1.a₃ ++
      (encodeRat x.1.a₄ ++ (encodeRat x.1.a₆ ++ encodeNat x.2)))) := by
    simp [encodeInput]
  simp only [parse, he, Function.iterate_succ_apply, Function.iterate_zero_apply, rdStep,
    rdRat_encodeRat, rdNat_encodeNat', List.nil_append, List.cons_append, tri]

theorem tnum_tri (q : ℚ) : tnum (tri q) = q.num := by
  simp only [tnum, tri, decide_eq_true_eq]
  split_ifs with h <;> omega

theorem tri_den (q : ℚ) : (tri q).2.2 = q.den := rfl

theorem intModelT_tri (W : WeierstrassCurve ℚ) :
    intModelT [tri W.a₁, tri W.a₂, tri W.a₃, tri W.a₄, tri W.a₆] = intModel W := by
  simp only [intModelT, tget, dprodT, scT, tnum_tri, tri_den, intModel, sc, dprod, List.getD_cons_zero,
    List.getD_cons_succ]

theorem G_spec (x : Input) : G (encodeInput x) = encodeInt (aFun x) := by
  rw [G, parse_encodeInput, intModelT_tri, aFun]

theorem primrec_bitsVal : Primrec bitsVal :=
  (Primrec.list_foldr (f := fun l : List Bool => l) (g := fun _ => 0)
    (h := fun _ (p : Bool × ℕ) => 2 * p.2 + p.1.toNat) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_double.comp (Primrec.snd.comp Primrec.snd))
      ((Primrec.dom_bool Bool.toNat).comp (Primrec.fst.comp Primrec.snd))).to₂).of_eq fun _ => rfl

theorem primrec_lenU : Primrec lenU :=
  (Primrec.list_length.comp (Primrec.list_takeWhile (p := fun b : Bool => b) Primrec.id)).of_eq fun _ => rfl

theorem primrec_rdNat : Primrec rdNat := by
  have hd : Primrec fun l : List Bool => l.drop (lenU l + 1) :=
    Primrec.list_drop.comp (Primrec.succ.comp primrec_lenU) Primrec.id
  exact Primrec.pair (primrec_bitsVal.comp (Primrec.list_take.comp primrec_lenU hd))
    (Primrec.list_drop.comp primrec_lenU hd)

theorem primrec_rdInt : Primrec rdInt :=
  Primrec.pair (Primrec.pair Primrec.list_headI (Primrec.fst.comp (primrec_rdNat.comp Primrec.list_tail)))
    (Primrec.snd.comp (primrec_rdNat.comp Primrec.list_tail))

theorem primrec_rdRat : Primrec rdRat := by
  have h2 : Primrec fun l : List Bool => rdNat (rdInt l).2 := primrec_rdNat.comp (Primrec.snd.comp primrec_rdInt)
  exact Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp primrec_rdInt))
    (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp primrec_rdInt)) (Primrec.fst.comp h2)))
    (Primrec.snd.comp h2)

theorem primrec_rdStep : Primrec rdStep := by
  have hr : Primrec fun s : List (Bool × ℕ × ℕ) × List Bool => rdRat s.2 := primrec_rdRat.comp Primrec.snd
  exact Primrec.pair (Primrec.list_append.comp Primrec.fst
    (Primrec.list_cons.comp (Primrec.fst.comp hr) (Primrec.const []))) (Primrec.snd.comp hr)

theorem primrec_parse : Primrec parse := by
  have hi : Primrec fun l : List Bool => rdStep^[5] ([], l) :=
    Primrec.nat_iterate (Primrec.const 5) (Primrec.pair (Primrec.const []) Primrec.id)
      (primrec_rdStep.comp Primrec.snd).to₂
  exact Primrec.pair (Primrec.fst.comp hi) (Primrec.fst.comp (primrec_rdNat.comp (Primrec.snd.comp hi)))

theorem primrec_tnum : Primrec tnum :=
  Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fst (Primrec.const true))
    (int_neg.comp (int_natCast.comp (Primrec.fst.comp Primrec.snd)))
    (int_natCast.comp (Primrec.fst.comp Primrec.snd))

theorem primrec_tget (i : ℕ) : Primrec fun ts : List (Bool × ℕ × ℕ) => tget ts i :=
  (Primrec.list_getD (false, 0, 1)).comp Primrec.id (Primrec.const i)

theorem primrec_dprodT : Primrec dprodT := by
  have h : ∀ i, Primrec fun ts : List (Bool × ℕ × ℕ) => (tget ts i).2.2 := fun i =>
    Primrec.snd.comp (Primrec.snd.comp (primrec_tget i))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (h 0) (h 1))
    (h 2)) (h 3)) (h 4)

theorem primrec_scT (i : ℕ) : Primrec₂ fun (t : Bool × ℕ × ℕ) (D : ℕ) => scT t D i :=
  int_mul.comp (primrec_tnum.comp Primrec.fst)
    (int_natCast.comp (Primrec.nat_div.comp (nat_pow.comp Primrec.snd (Primrec.const i))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))

theorem primrec_intModelT : Primrec intModelT := by
  have h : ∀ i e, Primrec fun ts : List (Bool × ℕ × ℕ) => scT (tget ts i) (dprodT ts) e := fun i e =>
    (primrec_scT e).comp (primrec_tget i) primrec_dprodT
  exact Primrec.pair (h 0 1) (Primrec.pair (h 1 2) (Primrec.pair (h 2 3) (Primrec.pair (h 3 4) (h 4 6))))

theorem encodeNat_eq_bits (n : ℕ) :
    encodeNat n = List.replicate n.bits.length true ++ false :: n.bits := by
  have hb : ((Nat.digits 2 n).map fun b => b == 1) = n.bits := by
    rw [Nat.digits_two_eq_bits, List.map_map]
    conv_rhs => rw [← List.map_id n.bits]
    congr 1
    funext b
    cases b <;> rfl
  simp only [encodeNat, hb, List.append_assoc, List.singleton_append]

theorem primrec_replicateT : Primrec fun n : ℕ => List.replicate n true :=
  (Primrec.list_map Primrec.list_range (Primrec.const true).to₂).of_eq fun n => by simp

theorem primrec_encodeNat : Primrec encodeNat :=
  (Primrec.list_append.comp (primrec_replicateT.comp (Primrec.list_length.comp Nat.primrec_bits))
    (Primrec.list_cons.comp (Primrec.const false) Nat.primrec_bits)).of_eq fun n =>
    (encodeNat_eq_bits n).symm

theorem primrec_encodeInt : Primrec encodeInt :=
  (Primrec.list_cons.comp (PrimrecPred.decide int_neg_pred) (primrec_encodeNat.comp int_natAbs)).of_eq
    fun _ => rfl

theorem primrec_G : Primrec G :=
  (primrec_encodeInt.comp (primrec_aval.comp (primrec_intModelT.comp (Primrec.fst.comp primrec_parse))
    (Primrec.snd.comp primrec_parse))).of_eq fun _ => rfl

end TM1212

end M16

section M17

namespace TM1212

open OMA.S_mo_376258

theorem aFun_tm2 : Nonempty (Turing.TM2Computable encodeInput encodeInt aFun) := by
  obtain ⟨h, -⟩ := Partrec.tm2PartComputable_list (g := fun l : List Bool => Part.some (G l))
    primrec_G.to_comp.partrec
  exact ⟨(h.ofList (f := fun a => Part.some (aFun a)) fun a => by
    rw [G_spec, Part.map_some]).toTM2Computable⟩

end TM1212

end M17

section M18

namespace TM1212

theorem main' : type_of% @OMA.S_mo_376258.main := by
  refine ⟨aFun, aFun_tm2, fun W hW => ?_⟩
  refine ⟨aval_zero _, aval_one _, fun m n h => aval_mul _ m n h, fun p _ => ⟨?_, fun k => ?_⟩⟩
  · show aval (intModel W) p = _
    rw [aval_prime _ p Fact.out, tr_eq W hW p]
  · show aval (intModel W) (p ^ (k + 2)) = _
    rw [aval_prime_pow _ p Fact.out k, tr_eq W hW p, eps_eq W hW p]
    rfl

end TM1212

end M18

theorem OMA.solution : type_of% @OMA.S_mo_376258.main := TM1212.main'
