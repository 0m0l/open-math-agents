import OMAReductions.R_opg_p_vs_np_R1_H2_R1

-- Problem: opg-p-vs-np, step R1.H2.R1.H2
-- Credit: @DothWalrus

/-!
# Step R1.H2.R1.H2: a concrete polynomial-time verifier

For every polynomial-time `f`, the relation on `(q, w)` which holds exactly when
`w = false :: encodeBitsWithEnd v ++ p` with `q = encodeBitsWithEnd (f v) ++ p` and
`p ++ [true]` an initial segment of `v` is computed by a polynomial-time multi-stack
machine on the input `encodeBitPair (q, w)`.

The verifier equals `A && !B && !C` (`verifier_eq`) for three functions of the same
input, combined with `bothComputableInPolyTime`.

* `Afun` (well-formedness): the finite-state transducer `aδ` writes `true` when the tag
  bit is `false` and the code of `v` ends; then `anyComputableInPolyTime` (`A_eq`).
* `Bfun` (`q ≠ encodeBitsWithEnd (f v) ++ p`): the transducer `tagδ` tags the code of `q`
  and `p` right and the decoded `v` left; the partition machine (`partComputable`) brings
  the left symbols to the front, giving the tagged pair `(v, encodeBitsWithEnd q ++ p)`;
  `pairMapComputableInPolyTime` applies `f`; the transducer `cmpδ` lays out
  `encodeBitsWithEnd (f v) ++ p` as left symbols and the decoded `q` as right symbols; the
  zipping machine (`zipComputable`) pairs the two strings position by position; a scan
  for a mismatch finishes (`B_good`).
* `Cfun` (failure of the initial-segment test): the transducer `cδ` writes `v` tagged left
  and `p ++ [true]` tagged right; the zipping machine and a scan for a position where the
  right entry exists and differs from the left one (`C_good`).

Tools, all proved in this file:
* `compTM`, `comp_run`, `compComputableInPolyTime`: sequential composition of two
  `FinTM2` machines with the exact step count, and the resulting closure of
  polynomial-time computability under composition (the output of the first machine is
  bounded through the stack growth lemma `output_length`);
* `anyComputableInPolyTime`: scan of the input for a symbol satisfying a predicate;
* `bothTM`, `bothComputableInPolyTime`: run two deciders on the same input and combine
  the two answers;
* `pmTM`, `pairMapComputableInPolyTime`: apply a machine to the first component of a
  tagged pair;
* `trTM`, `transducerComputable`: every finite-state transducer with bounded emission is
  computed in linear time;
* the zipping machine (`zipFun d y = (zipPad (y.filter d) (y.filter (¬ d))).reverse`, at
  most `4 n + 3` steps) and the stable partition machine
  (`partFun d y = y.filter d ++ y.filter (¬ d)`, at most `3 n + 3` steps).
-/

namespace R1H2

open OMA.S_opg_p_vs_np

section

open Turing Computability

/-- A bitstring is encoded on the input stack as itself. -/
def encodeBits : List Bool → List Bool := fun x => x

/-- An instance `x` and a certificate `c` are given to a verifier as the
symbols of `x` tagged `Sum.inl`, followed by the symbols of `c` tagged
`Sum.inr`. The tags make the boundary between the two unambiguous. -/
def encodePair : List Bool × List Bool → List (Bool ⊕ Bool) :=
  fun xc => xc.1.map Sum.inl ++ xc.2.map Sum.inr

end

section

open Turing Computability StateTransition Function

section

/-! ### Generic facts about iterating a step function -/

/-- If `emb` commutes with one step, it commutes with any number of steps. -/
theorem iterate_map {α β : Type*} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (h : ∀ a, g (emb a) = (f a).map emb) (n : ℕ) (o : Option α) :
    (flip bind g)^[n] (o.map emb) = ((flip bind f)^[n] o).map emb := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply]
    have : flip bind g (o.map emb) = (flip bind f o).map emb := by
      cases o with
      | none => rfl
      | some a => exact h a
    rw [this, ih]

/-- Polynomials with natural-number coefficients are monotone. -/
theorem eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial k a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h k)

/-! ### Initial and halting configurations in explicit form -/

theorem initList_eq (M : FinTM2) (l : List (M.Γ M.k₀)) :
    initList M l = ⟨some M.main, M.initialState, update (fun _ => []) M.k₀ l⟩ := by
  unfold initList
  congr 1
  funext k
  by_cases h : k = M.k₀
  · subst h
    simp
  · simp [h]

end

end

section

open Turing Computability StateTransition

/-- Stack alphabets of the constant machine: stack `false` is the input stack
(alphabet `αΓ`), stack `true` is the output stack (alphabet `Bool`). -/
abbrev constΓ (αΓ : Type) : Bool → Type := fun k => cond k Bool αΓ

/-- Stack contents: `l` on the input stack and `o` on the output stack. -/
def constStk {αΓ : Type} (l : List αΓ) (o : List Bool) : ∀ k, List (constΓ αΓ k)
  | false => l
  | true => o

end

section

open Turing Computability StateTransition Function

section

/-! ## Sequential composition of two machines -/

/-! ### Partial simulations -/

theorem iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih

/-- A partial simulation: `emb` need only commute with steps that succeed. -/
theorem iterate_emb {α β : Type*} (f : α → Option α) (g : β → Option β) (emb : α → β)
    (h : ∀ a a', f a = some a' → g (emb a) = some (emb a')) (n : ℕ) :
    ∀ a b, (flip bind f)^[n] (some a) = some b →
      (flip bind g)^[n] (some (emb a)) = some (emb b) := by
  induction n with
  | zero =>
    intro a b hab
    cases hab
    rfl
  | succ n ih =>
    intro a b hab
    rw [iterate_succ_apply] at hab ⊢
    cases hfa : f a with
    | none =>
      have : flip bind f (some a) = none := hfa
      rw [this, iterate_none] at hab
      cases hab
    | some a' =>
      have h₁ : flip bind f (some a) = some a' := hfa
      have h₂ : flip bind g (some (emb a)) = some (emb a') := h a a' hfa
      rw [h₁] at hab
      rw [h₂]
      exact ih a' b hab

theorem haltList_eq (M : FinTM2) (l : List (M.Γ M.k₁)) :
    haltList M l = ⟨none, M.initialState, update (fun _ => []) M.k₁ l⟩ := by
  unfold haltList
  congr 1
  funext k
  by_cases h : k = M.k₁
  · subst h
    simp
  · simp [h]

/-! ### Stack growth: the output is no longer than input plus `c * steps` -/

section Growth

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- The largest number of `push` nodes on a branch of a statement. -/
def maxPush : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => maxPush q + 1
  | .peek _ _ q => maxPush q
  | .pop _ _ q => maxPush q
  | .load _ q => maxPush q
  | .branch _ q₁ q₂ => max (maxPush q₁) (maxPush q₂)
  | .goto _ => 0
  | .halt => 0

theorem length_update_cons_le (S : ∀ k, List (Γ k)) (k' : K) (x : Γ k') (k : K) :
    (update S k' (x :: S k') k).length ≤ (S k).length + 1 := by
  by_cases h : k = k'
  · subst h
    simp
  · simp [h]

theorem length_update_tail_le (S : ∀ k, List (Γ k)) (k' : K) (k : K) :
    (update S k' (S k').tail k).length ≤ (S k).length := by
  by_cases h : k = k'
  · subst h
    simp
  · simp [h]

theorem stepAux_stk_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + maxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h₁ := ih v (update S k' (f v :: S k'))
    have h₂ := length_update_cons_le S k' (f v) k
    simp only [TM2.stepAux, maxPush]
    omega
  | peek k' f q ih =>
    simpa only [TM2.stepAux, maxPush] using ih _ _
  | pop k' f q ih =>
    have h₁ := ih (f v (S k').head?) (update S k' (S k').tail)
    have h₂ := length_update_tail_le S k' k
    simp only [TM2.stepAux, maxPush]
    omega
  | load f q ih =>
    simpa only [TM2.stepAux, maxPush] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h₁ := ih₁ v S
    have h₂ := ih₂ v S
    simp only [TM2.stepAux, maxPush]
    cases f v
    · simp only [Bool.cond_false]
      omega
    · simp only [Bool.cond_true]
      omega
  | goto f => simp [TM2.stepAux, maxPush]
  | halt => simp [TM2.stepAux, maxPush]

end Growth

/-- The largest number of pushes any single step of `M` can perform. -/
def pushBound (M : FinTM2) : ℕ :=
  @Finset.sup ℕ M.Λ _ _ (@Finset.univ M.Λ M.ΛFin) (fun l => maxPush (M.m l))

theorem maxPush_le_pushBound (M : FinTM2) (l : M.Λ) : maxPush (M.m l) ≤ pushBound M :=
  @Finset.le_sup ℕ M.Λ _ _ (@Finset.univ M.Λ M.ΛFin) (fun l => maxPush (M.m l)) l
    (@Finset.mem_univ M.Λ M.ΛFin l)

theorem step_stk_length (M : FinTM2) (c c' : TM2.Cfg M.Γ M.Λ M.σ)
    (h : TM2.step M.m c = some c') (k : M.K) :
    (c'.stk k).length ≤ (c.stk k).length + pushBound M := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    cases h'
    have h₁ := stepAux_stk_length (M.m l) v S k
    have h₂ := maxPush_le_pushBound M l
    show ((TM2.stepAux (M.m l) v S).stk k).length ≤ (S k).length + pushBound M
    omega

theorem iterate_stk_length (M : FinTM2) (k : M.K) (n : ℕ) :
    ∀ c c' : TM2.Cfg M.Γ M.Λ M.σ, (flip bind (TM2.step M.m))^[n] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + pushBound M * n := by
  induction n with
  | zero =>
    intro c c' h
    cases h
    simp
  | succ n ih =>
    intro c c' h
    rw [iterate_succ_apply] at h
    cases hc : TM2.step M.m c with
    | none =>
      have : flip bind (TM2.step M.m) (some c) = none := hc
      rw [this, iterate_none] at h
      cases h
    | some c₁ =>
      have h₁ : flip bind (TM2.step M.m) (some c) = some c₁ := hc
      rw [h₁] at h
      have h₂ := ih c₁ c' h
      have h₃ := step_stk_length M c c₁ hc k
      rw [Nat.mul_succ]
      omega

/-- If `M` maps `inp` to `out` in `n` steps then `out` is at most
`pushBound M * n` longer than `inp`. -/
theorem output_length (M : FinTM2) (inp : List (M.Γ M.k₀)) (out : List (M.Γ M.k₁)) (n : ℕ)
    (h : (flip bind M.step)^[n] (some (initList M inp)) = some (haltList M out)) :
    out.length ≤ inp.length + pushBound M * n := by
  rw [initList_eq, haltList_eq] at h
  have h₁ := iterate_stk_length M M.k₁ n _ _ h
  have h₂ : (update (fun _ => []) M.k₁ out : ∀ k, List (M.Γ k)) M.k₁ = out := update_self ..
  have h₃ : ((update (fun _ => []) M.k₀ inp : ∀ k, List (M.Γ k)) M.k₁).length ≤ inp.length := by
    by_cases hk : M.k₁ = M.k₀
    · rw [hk, update_self]
    · rw [update_of_ne hk]
      simp
  simp only [h₂] at h₁
  omega

/-! ### The composite machine -/

variable (M₁ M₂ : FinTM2) (t : M₁.Γ M₁.k₁ → M₂.Γ M₂.k₀)

/-- Stack alphabets of the composite. `none` is the scratch stack,
`some (Sum.inl k)` is stack `k` of `M₁`, `some (Sum.inr k)` is stack `k` of `M₂`. -/
abbrev Γ' : Option (M₁.K ⊕ M₂.K) → Type
  | none => M₂.Γ M₂.k₀
  | some (Sum.inl k) => M₁.Γ k
  | some (Sum.inr k) => M₂.Γ k

/-- Labels of the composite: labels of `M₁`, the phase B loop (`false`), the
phase C loop (`true`), labels of `M₂`. -/
abbrev Λ' : Type := M₁.Λ ⊕ (Bool ⊕ M₂.Λ)

/-- Internal states of the composite: a state of each machine and a register
for the symbol in transit during phases B and C. -/
abbrev σ' : Type := M₁.σ × M₂.σ × Option (M₂.Γ M₂.k₀)

section PushOpt

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

open Classical in
/-- Push the symbol `get s` if there is one. No default symbol is needed: if
the alphabet is empty the push is omitted. -/
noncomputable def pushOpt (k : K) (get : σ → Option (Γ k)) (q : TM2.Stmt Γ Λ σ) :
    TM2.Stmt Γ Λ σ :=
  if h : Nonempty (Γ k) then .push k (fun s => (get s).getD (Classical.choice h)) q else q

theorem stepAux_pushOpt (k : K) (get : σ → Option (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (g : Γ k) (hg : get v = some g) :
    TM2.stepAux (pushOpt k get q) v S = TM2.stepAux q v (update S k (g :: S k)) := by
  have h : Nonempty (Γ k) := ⟨g⟩
  simp [pushOpt, h, TM2.stepAux, hg]

end PushOpt

/-- A statement of `M₁`, relabelled for the composite; `halt` jumps to phase B. -/
def tr₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (tr₁ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (tr₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (tr₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (tr₁ q₁) (tr₁ q₂)
  | .goto f => .goto (fun s => Sum.inl (f s.1))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl false))

/-- A statement of `M₂`, relabelled for the composite. -/
def tr₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (tr₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (tr₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (tr₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (tr₂ q₁) (tr₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.2.1)))
  | .halt => .halt

/-- The program of the composite. -/
noncomputable def prog : Λ' M₁ M₂ → TM2.Stmt (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)
  | Sum.inl l => tr₁ M₁ M₂ (M₁.m l)
  | Sum.inr (Sum.inl false) =>
    .pop (some (Sum.inl M₁.k₁)) (fun s (o : Option (M₁.Γ M₁.k₁)) => (s.1, s.2.1, o.map t))
      (.branch (fun s => s.2.2.isNone) (.goto fun _ => Sum.inr (Sum.inl true))
        (pushOpt (Γ := Γ' M₁ M₂) none (fun s => s.2.2)
          (.goto fun _ => Sum.inr (Sum.inl false))))
  | Sum.inr (Sum.inl true) =>
    .pop none (fun s (o : Option (M₂.Γ M₂.k₀)) => (s.1, s.2.1, o))
      (.branch (fun s => s.2.2.isNone) (.goto fun _ => Sum.inr (Sum.inr M₂.main))
        (pushOpt (Γ := Γ' M₁ M₂) (some (Sum.inr M₂.k₀)) (fun s => s.2.2)
          (.goto fun _ => Sum.inr (Sum.inl true))))
  | Sum.inr (Sum.inr l) => tr₂ M₁ M₂ (M₂.m l)

/-- The composite as a bundled machine. -/
noncomputable def compTM : FinTM2 where
  K := Option (M₁.K ⊕ M₂.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M₁.kFin
    letI := M₂.kFin
    exact inferInstance
  k₀ := some (Sum.inl M₁.k₀)
  k₁ := some (Sum.inr M₂.k₁)
  Γ := Γ' M₁ M₂
  Λ := Λ' M₁ M₂
  main := Sum.inl M₁.main
  ΛFin := by
    letI := M₁.ΛFin
    letI := M₂.ΛFin
    exact inferInstance
  σ := σ' M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none)
  σFin := by
    letI := M₁.σFin
    letI := M₂.σFin
    letI := M₂.Γk₀Fin
    exact inferInstance
  Γk₀Fin := M₁.Γk₀Fin
  m := prog M₁ M₂ t

/-! ### Stacks of the composite -/

/-- The stacks of the composite, given the scratch stack and the stacks of
the two machines. -/
def mkStk (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k, List (Γ' M₁ M₂ k)
  | none => scr
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

variable {M₁ M₂}

@[simp] theorem mkStk_scr (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) : mkStk M₁ M₂ scr S₁ S₂ none = scr := rfl

@[simp] theorem mkStk_one (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) :
    mkStk M₁ M₂ scr S₁ S₂ (some (Sum.inl k)) = S₁ k := rfl

@[simp] theorem mkStk_two (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) :
    mkStk M₁ M₂ scr S₁ S₂ (some (Sum.inr k)) = S₂ k := rfl

theorem update_mkStk_scr (scr scr' : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) none scr' = mkStk M₁ M₂ scr' S₁ S₂ := by
  funext k
  rcases k with _ | k | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem update_mkStk_one (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) (x : List (M₁.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x = mkStk M₁ M₂ scr (update S₁ k x) S₂ := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k')) x (some (Sum.inl k')) =
        update S₁ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inl k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inl k) := by simpa using h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x (some (Sum.inl k')) =
        update S₁ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl
  · exact update_of_ne (by simp) ..

theorem update_mkStk_two (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) (x : List (M₂.Γ k)) :
    update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x = mkStk M₁ M₂ scr S₁ (update S₂ k x) := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k')) x (some (Sum.inr k')) =
        update S₂ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inr k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inr k) := by simpa using h
      show update (mkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x (some (Sum.inr k')) =
        update S₂ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem mkStk_nil :
    mkStk M₁ M₂ [] (fun _ => []) (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | k | k <;> rfl

theorem update_nil_nil {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    update (fun _ => [] : ∀ k, List (Γ k)) k [] = fun _ => [] :=
  update_eq_self k (fun _ => [] : ∀ k, List (Γ k))

/-! ### Phases A and D: simulation of the two machines -/

/-- A configuration of `M₁` as a configuration of the composite. A halted
configuration of `M₁` becomes the entry point of phase B. -/
def emb₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) :
    TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl false)) Sum.inl), (c.var, v₂, r), mkStk M₁ M₂ scr c.stk S₂⟩

/-- A configuration of `M₂` as a configuration of the composite. -/
def emb₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂) :=
  ⟨c.l.map (fun l => Sum.inr (Sum.inr l)), (v₁, c.var, r), mkStk M₁ M₂ scr S₁ c.stk⟩

theorem stepAux_tr₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (v : M₁.σ)
    (S : ∀ k, List (M₁.Γ k)) :
    TM2.stepAux (tr₁ M₁ M₂ q) (v, v₂, r) (mkStk M₁ M₂ scr S S₂) =
      emb₁ v₂ r scr S₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [tr₁, update_mkStk_one] using ih _ _
  | peek k f q ih => simpa [tr₁] using ih _ _
  | pop k f q ih => simpa [tr₁, update_mkStk_one] using ih _ _
  | load f q ih => simpa [tr₁] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr₁, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem stepAux_tr₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (v : M₂.σ)
    (S : ∀ k, List (M₂.Γ k)) :
    TM2.stepAux (tr₂ M₁ M₂ q) (v₁, v, r) (mkStk M₁ M₂ scr S₁ S) =
      emb₂ v₁ r scr S₁ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [tr₂, update_mkStk_two] using ih _ _
  | peek k f q ih => simpa [tr₂] using ih _ _
  | pop k f q ih => simpa [tr₂, update_mkStk_two] using ih _ _
  | load f q ih => simpa [tr₂] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [tr₂, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem step_emb₁ (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₂ : ∀ k, List (M₂.Γ k)) (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ)
    (h : TM2.step M₁.m c = some c') :
    TM2.step (prog M₁ M₂ t) (emb₁ v₂ r scr S₂ c) = some (emb₁ v₂ r scr S₂ c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M₁.m l) v S) = some c' := h
    cases h'
    exact congrArg some (stepAux_tr₁ v₂ r scr S₂ (M₁.m l) v S)

theorem step_emb₂ (v₁ : M₁.σ) (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.step (prog M₁ M₂ t) (emb₂ v₁ r scr S₁ c) =
      (TM2.step M₂.m c).map (emb₂ v₁ r scr S₁) := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => exact congrArg some (stepAux_tr₂ v₁ r scr S₁ (M₂.m l) v S)

/-! ### Phase B: move `M₁`'s output onto the scratch stack, translating -/

theorem step_B_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (g : M₁.Γ M₁.k₁)
    (w : List (M₁.Γ M₁.k₁)) (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ (g :: w)) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, some (t g)),
        mkStk M₁ M₂ (t g :: scr) (update S₁ M₁.k₁ w) S₂⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, mkStk_one, update_self, List.head?_cons,
    Option.map_some, Option.isNone_some, Bool.cond_false, List.tail_cons, update_mkStk_one,
    update_idem]
  refine congrArg some ((stepAux_pushOpt (Γ := Γ' M₁ M₂) none
    (fun s : σ' M₁ M₂ => s.2.2) _ (v₁, v₂, some (t g)) _ (t g) rfl).trans ?_)
  simp [TM2.stepAux, update_mkStk_scr]

theorem step_B_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀))
    (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, none),
        mkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ := by
  simp [TM2.step, prog, TM2.stepAux, update_mkStk_one]

theorem B_loop (v₁ : M₁.σ) (v₂ : M₂.σ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (w : List (M₁.Γ M₁.k₁)) :
    ∀ (r : Option (M₂.Γ M₂.k₀)) (scr : List (M₂.Γ M₂.k₀)),
      ∃ r', (flip bind (TM2.step (prog M₁ M₂ t)))^[w.length]
          (some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
            mkStk M₁ M₂ scr (update S₁ M₁.k₁ w) S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r'),
          mkStk M₁ M₂ ((w.map t).reverse ++ scr) (update S₁ M₁.k₁ []) S₂⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons g w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some (t g)) (t g :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M₁ M₂ t))
        (some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r),
          mkStk M₁ M₂ scr (update S₁ M₁.k₁ (g :: w)) S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, some (t g)),
          mkStk M₁ M₂ (t g :: scr) (update S₁ M₁.k₁ w) S₂⟩ :=
      step_B_cons t v₁ v₂ r g w scr S₁ S₂
    rw [this, hr']
    simp

/-! ### Phase C: move the scratch stack onto `M₂`'s input stack -/

theorem step_C_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀)) (g : M₂.Γ M₂.k₀)
    (scr : List (M₂.Γ M₂.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r),
        mkStk M₁ M₂ (g :: scr) S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, some g),
        mkStk M₁ M₂ scr S₁ (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))⟩ := by
  simp only [TM2.step, prog, TM2.stepAux, mkStk_scr, List.head?_cons,
    Option.isNone_some, Bool.cond_false, List.tail_cons, update_mkStk_scr]
  refine congrArg some ((stepAux_pushOpt (Γ := Γ' M₁ M₂) (some (Sum.inr M₂.k₀))
    (fun s : σ' M₁ M₂ => s.2.2) _ (v₁, v₂, some g) _ g rfl).trans ?_)
  simp [TM2.stepAux, update_mkStk_two]

theorem step_C_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₂.Γ M₂.k₀))
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (prog M₁ M₂ t) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r),
        mkStk M₁ M₂ [] S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inr M₂.main)), (v₁, v₂, none), mkStk M₁ M₂ [] S₁ S₂⟩ := by
  simp [TM2.step, prog, TM2.stepAux, update_mkStk_scr]

theorem C_loop (v₁ : M₁.σ) (v₂ : M₂.σ) (S₁ : ∀ k, List (M₁.Γ k)) (u : List (M₂.Γ M₂.k₀)) :
    ∀ (r : Option (M₂.Γ M₂.k₀)) (S₂ : ∀ k, List (M₂.Γ k)),
      ∃ r', (flip bind (TM2.step (prog M₁ M₂ t)))^[u.length]
          (some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r), mkStk M₁ M₂ u S₁ S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r'),
          mkStk M₁ M₂ [] S₁ (update S₂ M₂.k₀ (u.reverse ++ S₂ M₂.k₀))⟩ := by
  induction u with
  | nil =>
    intro r S₂
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons g u ih =>
    intro r S₂
    obtain ⟨r', hr'⟩ := ih (some g) (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (prog M₁ M₂ t))
        (some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r), mkStk M₁ M₂ (g :: u) S₁ S₂⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, some g),
          mkStk M₁ M₂ u S₁ (update S₂ M₂.k₀ (g :: S₂ M₂.k₀))⟩ :=
      step_C_cons t v₁ v₂ r g u S₁ S₂
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Initial and halting configurations of the composite -/

theorem initList_compTM (inp : List (M₁.Γ M₁.k₀)) :
    initList (compTM M₁ M₂ t) inp =
      ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩ := by
  refine (initList_eq (compTM M₁ M₂ t) inp).trans ?_
  show (⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
    update (fun _ => []) (some (Sum.inl M₁.k₀)) inp⟩ :
      TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)) = _
  rw [← update_mkStk_one, mkStk_nil]
  rfl

theorem haltList_compTM (out : List (M₂.Γ M₂.k₁)) :
    haltList (compTM M₁ M₂ t) out =
      ⟨none, (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩ := by
  refine (haltList_eq (compTM M₁ M₂ t) out).trans ?_
  show (⟨none, (M₁.initialState, M₂.initialState, none),
    update (fun _ => []) (some (Sum.inr M₂.k₁)) out⟩ :
      TM2.Cfg (Γ' M₁ M₂) (Λ' M₁ M₂) (σ' M₁ M₂)) = _
  rw [← update_mkStk_two, mkStk_nil]
  rfl

/-! ### The whole run -/

/-- If `M₁` maps `inp` to `mid` in `n₁` steps and `M₂` maps the translation
of `mid` to `out` in `n₂` steps, the composite maps `inp` to `out` in
`n₂ + (1 + (|mid| + (1 + (|mid| + n₁))))` steps. -/
theorem comp_run (inp : List (M₁.Γ M₁.k₀)) (mid : List (M₁.Γ M₁.k₁))
    (mid' : List (M₂.Γ M₂.k₀)) (hmid : mid.map t = mid') (out : List (M₂.Γ M₂.k₁))
    (n₁ n₂ : ℕ)
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ mid))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ mid')) = some (haltList M₂ out)) :
    (flip bind (compTM M₁ M₂ t).step)^[n₂ + (1 + (mid.length + (1 + (mid.length + n₁))))]
        (some (initList (compTM M₁ M₂ t) inp)) =
      some (haltList (compTM M₁ M₂ t) out) := by
  subst hmid
  rw [initList_compTM, haltList_compTM]
  show (flip bind (TM2.step (prog M₁ M₂ t)))^[n₂ + (1 + (mid.length + (1 + (mid.length + n₁))))]
      (some ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
    some ⟨none, (M₁.initialState, M₂.initialState, none),
      mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩
  rw [initList_eq, haltList_eq] at h₁ h₂
  have hA : (flip bind (TM2.step (prog M₁ M₂ t)))^[n₁]
      (some ⟨some (Sum.inl M₁.main), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl false)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ mid) (fun _ => [])⟩ :=
    iterate_emb (TM2.step M₁.m) (TM2.step (prog M₁ M₂ t))
      (emb₁ M₂.initialState none [] (fun _ => []))
      (step_emb₁ t M₂.initialState none [] (fun _ => [])) n₁ _ _ h₁
  obtain ⟨r₁, hB⟩ := B_loop t M₁.initialState M₂.initialState (fun _ => []) (fun _ => [])
    mid none []
  rw [List.append_nil, update_nil_nil] at hB
  obtain ⟨r₂, hC⟩ := C_loop t M₁.initialState M₂.initialState (fun _ => [])
    (mid.map t).reverse none (fun _ => [])
  rw [List.length_reverse, List.length_map, List.reverse_reverse, List.append_nil] at hC
  have hD := iterate_map (TM2.step M₂.m) (TM2.step (prog M₁ M₂ t))
    (emb₂ M₁.initialState none [] (fun _ => []))
    (step_emb₂ t M₁.initialState none [] (fun _ => [])) n₂
    (some ⟨some M₂.main, M₂.initialState, update (fun _ => []) M₂.k₀ (mid.map t)⟩)
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, hA, hB,
    iterate_one]
  have s₁ : flip bind (TM2.step (prog M₁ M₂ t))
      (some ⟨some (Sum.inr (Sum.inl false)), (M₁.initialState, M₂.initialState, r₁),
        mkStk M₁ M₂ (mid.map t).reverse (fun _ => []) (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl true)), (M₁.initialState, M₂.initialState, none),
        mkStk M₁ M₂ (mid.map t).reverse (fun _ => []) (fun _ => [])⟩ := by
    have := step_B_nil t M₁.initialState M₂.initialState r₁ (mid.map t).reverse
      (fun _ => []) (fun _ => [])
    rw [update_nil_nil] at this
    exact this
  rw [s₁, hC]
  have s₂ : flip bind (TM2.step (prog M₁ M₂ t))
      (some ⟨some (Sum.inr (Sum.inl true)), (M₁.initialState, M₂.initialState, r₂),
        mkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₀ (mid.map t))⟩) = _ :=
    step_C_nil t M₁.initialState M₂.initialState r₂ _ _
  rw [s₂]
  have h₂' : (flip bind (TM2.step M₂.m))^[n₂]
      (some ⟨some M₂.main, M₂.initialState, update (fun _ => []) M₂.k₀ (mid.map t)⟩) =
      some ⟨none, M₂.initialState, update (fun _ => []) M₂.k₁ out⟩ := h₂
  rw [h₂'] at hD
  exact hD

/-- The step count of `comp_run` is bounded by a polynomial in the input
length. -/
theorem comp_time (p₁ p₂ : Polynomial ℕ) (c N n₁ n₂ m : ℕ) (h₁ : n₁ ≤ p₁.eval N)
    (hm : m ≤ N + c * n₁) (h₂ : n₂ ≤ p₂.eval m) :
    n₂ + (1 + (m + (1 + (m + n₁)))) ≤
      (p₂.comp (Polynomial.X + Polynomial.C c * p₁) +
        Polynomial.C 2 * (Polynomial.X + Polynomial.C c * p₁) + Polynomial.C 2 + p₁).eval N := by
  have h₃ : c * n₁ ≤ c * p₁.eval N := Nat.mul_le_mul_left c h₁
  have h₄ : m ≤ N + c * p₁.eval N := by omega
  have h₅ := eval_mono p₂ h₄
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_comp]
  generalize c * Polynomial.eval N p₁ = z at *
  omega

/-- `comp_run` and `comp_time` packaged for one input. -/
theorem comp_steps_le (inp : List (M₁.Γ M₁.k₀)) (mid : List (M₁.Γ M₁.k₁)) (n₁ n₂ N m : ℕ)
    (p₁ p₂ : Polynomial ℕ)
    (h : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ mid))
    (hN : inp.length = N) (hm : mid.length = m) (h₁ : n₁ ≤ p₁.eval N) (h₂ : n₂ ≤ p₂.eval m) :
    n₂ + (1 + (mid.length + (1 + (mid.length + n₁)))) ≤
      (p₂.comp (Polynomial.X + Polynomial.C (pushBound M₁) * p₁) +
        Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound M₁) * p₁) +
          Polynomial.C 2 + p₁).eval N := by
  have := output_length M₁ inp mid n₁ h
  rw [hN, hm] at this
  rw [hm]
  exact comp_time p₁ p₂ (pushBound M₁) N n₁ n₂ m h₁ this h₂

theorem map_trans {A B C : Type} (e₁ : A ≃ B) (e₂ : C ≃ B) (l : List B) :
    (l.map e₁.invFun).map (fun x => e₂.invFun (e₁ x)) = l.map e₂.invFun := by
  rw [List.map_map]
  congr 1
  funext x
  simp

end

/-- Sequential composition of polynomial-time machines. -/
noncomputable def compComputableInPolyTime {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f) (hg : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := compTM hf.tm hg.tm (fun x => hg.inputAlphabet.invFun (hf.outputAlphabet x))
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hg.time.comp (Polynomial.X + Polynomial.C (pushBound hf.tm) * hf.time) +
    Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound hf.tm) * hf.time) +
      Polynomial.C 2 + hf.time
  outputsFun := fun a =>
    { steps := (hg.outputsFun (f a)).steps +
        (1 + ((List.map hf.outputAlphabet.invFun (eb (f a))).length +
          (1 + ((List.map hf.outputAlphabet.invFun (eb (f a))).length +
            (hf.outputsFun a).steps))))
      evals_in_steps := comp_run _ _ _ _ (map_trans hf.outputAlphabet hg.inputAlphabet _) _ _ _
        (hf.outputsFun a).evals_in_steps (hg.outputsFun (f a)).evals_in_steps
      steps_le_m := comp_steps_le _ _ _ _ _ _ _ _ (hf.outputsFun a).evals_in_steps
        (List.length_map _) (List.length_map _) (hf.outputsFun a).steps_le_m
        (hg.outputsFun (f a)).steps_le_m }

end

section

open Turing Computability StateTransition Function

section

/-! ### Chaining runs of a step function -/

/-- `b` is reached from `a` in exactly `n` steps. -/
def Reach {α : Type} (f : α → Option α) (n : ℕ) (a b : α) : Prop :=
  (flip bind f)^[n] (some a) = some b

theorem Reach.refl {α : Type} (f : α → Option α) (a : α) : Reach f 0 a a := rfl

theorem Reach.trans {α : Type} {f : α → Option α} {m k : ℕ} {a b c : α}
    (h₁ : Reach f m a b) (h₂ : Reach f k b c) : Reach f (m + k) a c := by
  unfold Reach at *
  rw [Nat.add_comm, iterate_add_apply, h₁]
  exact h₂

theorem Reach.head {α : Type} {f : α → Option α} {n : ℕ} {a b c : α}
    (h₁ : f a = some b) (h₂ : Reach f n b c) : Reach f (n + 1) a c := by
  unfold Reach at *
  rw [iterate_succ_apply]
  have : flip bind f (some a) = some b := h₁
  rw [this]
  exact h₂

theorem Reach.single {α : Type} {f : α → Option α} {a b : α}
    (h : f a = some b) : Reach f 1 a b := h

end

end

section

open Turing Computability StateTransition Function

/-! ## Scanning the input for a symbol -/

section

/-- The program of the scanning machine. The internal state is a pair
(flag the input stack was empty at the last pop, accumulator some symbol
popped so far satisfied `pred`). -/
def anyStmt (αΓ : Type) (pred : αΓ → Bool) : TM2.Stmt (constΓ αΓ) Unit (Bool × Bool) :=
  TM2.Stmt.pop false (fun s (o : Option αΓ) => (o.isNone, s.2 || o.any pred))
    (TM2.Stmt.branch (fun v => v.1)
      (TM2.Stmt.push true (fun v => v.2)
        (TM2.Stmt.load (fun _ => (false, false)) TM2.Stmt.halt))
      (TM2.Stmt.load (fun v => (false, v.2)) (TM2.Stmt.goto fun _ => ())))

/-- The machine that scans its input and reports whether some symbol satisfies `pred`. -/
def anyTM (αΓ : Type) [Fintype αΓ] (pred : αΓ → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := constΓ αΓ
  Λ := Unit
  main := ()
  σ := Bool × Bool
  initialState := (false, false)
  Γk₀Fin := inferInstanceAs (Fintype αΓ)
  m _ := anyStmt αΓ pred

/-- The running configuration with accumulator `acc` and `l` left on the input stack. -/
def anyCfg {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) (l : List αΓ) :
    (anyTM αΓ pred).Cfg :=
  { l := some (), var := (false, acc), stk := constStk l [] }

theorem any_initList {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (l : List αΓ) :
    initList (anyTM αΓ pred) l = anyCfg pred false l := by
  unfold initList anyCfg
  congr 1
  funext k
  cases k <;> rfl

theorem any_haltList {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (o : List Bool) :
    haltList (anyTM αΓ pred) o =
      ({ l := none, var := (false, false), stk := constStk ([] : List αΓ) o } :
        (anyTM αΓ pred).Cfg) := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem any_step_cons {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) (a : αΓ)
    (l : List αΓ) :
    (anyTM αΓ pred).step (anyCfg pred acc (a :: l)) =
      some (anyCfg pred (acc || pred a) l) := by
  have h : (anyTM αΓ pred).step (anyCfg pred acc (a :: l)) =
      some ({ l := some (), var := (false, acc || pred a),
              stk := Function.update (constStk (a :: l) []) false l } :
        (anyTM αΓ pred).Cfg) := rfl
  rw [h]
  unfold anyCfg
  congr 2
  funext k
  cases k <;> rfl

theorem any_step_nil {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) :
    (anyTM αΓ pred).step (anyCfg pred acc ([] : List αΓ)) =
      some (haltList (anyTM αΓ pred) [acc]) := by
  have h : (anyTM αΓ pred).step (anyCfg pred acc ([] : List αΓ)) =
      some ({ l := none, var := (false, false),
              stk := Function.update
                (Function.update (constStk ([] : List αΓ) []) false ([] : List αΓ))
                true ([acc || false] : List Bool) } :
        (anyTM αΓ pred).Cfg) := rfl
  refine h.trans (congrArg some ((?_ : _ = _).trans (any_haltList pred [acc]).symm))
  congr 1
  funext k
  cases k
  · rfl
  · show [acc || false] = [acc]
    rw [Bool.or_false]

theorem any_iterate {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (acc : Bool) (l : List αΓ) :
    (flip bind (anyTM αΓ pred).step)^[l.length + 1] (some (anyCfg pred acc l)) =
      some (haltList (anyTM αΓ pred) [acc || l.any pred]) := by
  induction l generalizing acc with
  | nil =>
    rw [List.any_nil, Bool.or_false]
    exact any_step_nil pred acc
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have : flip bind (anyTM αΓ pred).step (some (anyCfg pred acc (a :: l))) =
        some (anyCfg pred (acc || pred a) l) := any_step_cons pred acc a l
    rw [this, List.any_cons, ← Bool.or_assoc]
    exact ih (acc || pred a)

/-- On any input `l` the scanning machine outputs `[l.any pred]` in `l.length + 1` steps. -/
def anyOutputsInTime {αΓ : Type} [Fintype αΓ] (pred : αΓ → Bool) (l : List αΓ) :
    TM2OutputsInTime (anyTM αΓ pred) l (some [l.any pred]) (l.length + 1) where
  steps := l.length + 1
  evals_in_steps := by
    rw [any_initList]
    have h := any_iterate pred false l
    rw [Bool.false_or] at h
    exact h
  steps_le_m := le_refl _

end

/-- Scanning the encoded input for a symbol satisfying `pred` is computable in
polynomial (indeed linear) time. -/
noncomputable def anyComputableInPolyTime {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ)
    (pred : αΓ → Bool) :
    TM2ComputableInPolyTime ea encodeBool (fun a => (ea a).any pred) where
  tm := anyTM αΓ pred
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun a := by
    have h := anyOutputsInTime pred (ea a)
    have e1 : List.map (Equiv.refl αΓ).invFun (ea a) = ea a := by simp
    have e2 : List.map (Equiv.refl Bool).invFun (encodeBool ((ea a).any pred)) =
        [(ea a).any pred] := by
      simp [encodeBool, pure]
    have e3 : (Polynomial.X + 1 : Polynomial ℕ).eval (ea a).length = (ea a).length + 1 := by
      simp
    rw [e3]
    exact e1.symm ▸ e2.symm ▸ h

/-! ## Two deciders on the same input -/

section

variable (M₁ M₂ : FinTM2) (t : M₁.Γ M₁.k₀ → M₂.Γ M₂.k₀) (o₁ : M₁.Γ M₁.k₁ → Bool)
  (o₂ : M₂.Γ M₂.k₁ → Bool) (w : Option Bool → Option Bool → M₂.Γ M₂.k₁)

/-- Stack alphabets. `none` is the scratch stack, `some (Sum.inl k)` is stack
`k` of `M₁`, `some (Sum.inr k)` is stack `k` of `M₂`. -/
abbrev bothΓ : Option (M₁.K ⊕ M₂.K) → Type
  | none => M₁.Γ M₁.k₀
  | some (Sum.inl k) => M₁.Γ k
  | some (Sum.inr k) => M₂.Γ k

/-- Labels: `Sum.inl false` and `Sum.inl true` are the loops of phases 1 and
2, `Sum.inr (Sum.inl false)` is phase 4, `Sum.inr (Sum.inl true)` is phase 6,
the rest are the labels of `M₁` and of `M₂`. -/
abbrev bothΛ : Type := Bool ⊕ (Bool ⊕ (M₁.Λ ⊕ M₂.Λ))

/-- Internal states: a state of each machine, a register for the symbol in
transit during phases 1 and 2, and one register for each answer bit. -/
abbrev bothσ : Type := M₁.σ × M₂.σ × Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool

/-- A statement of `M₁`, relabelled; `halt` jumps to phase 4. -/
def bothTr₁ : TM2.Stmt M₁.Γ M₁.Λ M₁.σ → TM2.Stmt (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)
  | .push k f q => .push (some (Sum.inl k)) (fun s => f s.1) (bothTr₁ q)
  | .peek k f q => .peek (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (bothTr₁ q)
  | .pop k f q => .pop (some (Sum.inl k)) (fun s o => (f s.1 o, s.2)) (bothTr₁ q)
  | .load f q => .load (fun s => (f s.1, s.2)) (bothTr₁ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (bothTr₁ q₁) (bothTr₁ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (Sum.inl (f s.1))))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl false))

/-- A statement of `M₂`, relabelled; `halt` jumps to phase 6. -/
def bothTr₂ : TM2.Stmt M₂.Γ M₂.Λ M₂.σ → TM2.Stmt (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)
  | .push k f q => .push (some (Sum.inr k)) (fun s => f s.2.1) (bothTr₂ q)
  | .peek k f q => .peek (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (bothTr₂ q)
  | .pop k f q => .pop (some (Sum.inr k)) (fun s o => (s.1, f s.2.1 o, s.2.2)) (bothTr₂ q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (bothTr₂ q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (bothTr₂ q₁) (bothTr₂ q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (Sum.inr (f s.2.1))))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl true))

/-- The program. -/
noncomputable def bothProg : bothΛ M₁ M₂ → TM2.Stmt (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)
  | Sum.inl false =>
    .pop (some (Sum.inl M₁.k₀)) (fun s (o : Option (M₁.Γ M₁.k₀)) => (s.1, s.2.1, o, s.2.2.2))
      (.branch (fun s => s.2.2.1.isNone) (.goto fun _ => Sum.inl true)
        (pushOpt (Γ := bothΓ M₁ M₂) none (fun s => s.2.2.1)
          (.goto fun _ => Sum.inl false)))
  | Sum.inl true =>
    .pop none (fun s (o : Option (M₁.Γ M₁.k₀)) => (s.1, s.2.1, o, s.2.2.2))
      (.branch (fun s => s.2.2.1.isNone) (.goto fun _ => Sum.inr (Sum.inr (Sum.inl M₁.main)))
        (pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inl M₁.k₀)) (fun s => s.2.2.1)
          (pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inr M₂.k₀)) (fun s => s.2.2.1.map t)
            (.goto fun _ => Sum.inl true))))
  | Sum.inr (Sum.inl false) =>
    .pop (some (Sum.inl M₁.k₁))
      (fun s (o : Option (M₁.Γ M₁.k₁)) => (s.1, s.2.1, s.2.2.1, o.map o₁, s.2.2.2.2))
      (.goto fun _ => Sum.inr (Sum.inr (Sum.inr M₂.main)))
  | Sum.inr (Sum.inl true) =>
    .pop (some (Sum.inr M₂.k₁))
      (fun s (o : Option (M₂.Γ M₂.k₁)) => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, o.map o₂))
      (.push (some (Sum.inr M₂.k₁)) (fun s => w s.2.2.2.1 s.2.2.2.2)
        (.load (fun s => (s.1, s.2.1, none, none, none)) .halt))
  | Sum.inr (Sum.inr (Sum.inl l)) => bothTr₁ M₁ M₂ (M₁.m l)
  | Sum.inr (Sum.inr (Sum.inr l)) => bothTr₂ M₁ M₂ (M₂.m l)

/-- The combined machine. -/
noncomputable def bothTM : FinTM2 where
  K := Option (M₁.K ⊕ M₂.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M₁.kFin
    letI := M₂.kFin
    exact inferInstance
  k₀ := some (Sum.inl M₁.k₀)
  k₁ := some (Sum.inr M₂.k₁)
  Γ := bothΓ M₁ M₂
  Λ := bothΛ M₁ M₂
  main := Sum.inl false
  ΛFin := by
    letI := M₁.ΛFin
    letI := M₂.ΛFin
    exact inferInstance
  σ := bothσ M₁ M₂
  initialState := (M₁.initialState, M₂.initialState, none, none, none)
  σFin := by
    letI := M₁.σFin
    letI := M₂.σFin
    letI := M₁.Γk₀Fin
    exact inferInstance
  Γk₀Fin := M₁.Γk₀Fin
  m := bothProg M₁ M₂ t o₁ o₂ w

/-! ### Stacks -/

/-- The stacks of the combined machine, given the scratch stack and the
stacks of the two machines. -/
def bothMkStk (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k, List (bothΓ M₁ M₂ k)
  | none => scr
  | some (Sum.inl k) => S₁ k
  | some (Sum.inr k) => S₂ k

variable {M₁ M₂}

@[simp] theorem bothMkStk_scr (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) : bothMkStk M₁ M₂ scr S₁ S₂ none = scr := rfl

@[simp] theorem bothMkStk_one (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) :
    bothMkStk M₁ M₂ scr S₁ S₂ (some (Sum.inl k)) = S₁ k := rfl

@[simp] theorem bothMkStk_two (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) :
    bothMkStk M₁ M₂ scr S₁ S₂ (some (Sum.inr k)) = S₂ k := rfl

theorem both_update_mkStk_scr (scr scr' : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    update (bothMkStk M₁ M₂ scr S₁ S₂) none scr' = bothMkStk M₁ M₂ scr' S₁ S₂ := by
  funext k
  rcases k with _ | k | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem both_update_mkStk_one (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₁.K) (x : List (M₁.Γ k)) :
    update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x =
      bothMkStk M₁ M₂ scr (update S₁ k x) S₂ := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k')) x (some (Sum.inl k')) =
        update S₁ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inl k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inl k) := by simpa using h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inl k)) x (some (Sum.inl k')) =
        update S₁ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl
  · exact update_of_ne (by simp) ..

theorem both_update_mkStk_two (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) (k : M₂.K) (x : List (M₂.Γ k)) :
    update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x =
      bothMkStk M₁ M₂ scr S₁ (update S₂ k x) := by
  funext k'
  rcases k' with _ | k' | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k')) x (some (Sum.inr k')) =
        update S₂ k' x k'
      rw [update_self, update_self]
    · have h' : (some (Sum.inr k') : Option (M₁.K ⊕ M₂.K)) ≠ some (Sum.inr k) := by simpa using h
      show update (bothMkStk M₁ M₂ scr S₁ S₂) (some (Sum.inr k)) x (some (Sum.inr k')) =
        update S₂ k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem bothMkStk_nil :
    bothMkStk M₁ M₂ [] (fun _ => []) (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | k | k <;> rfl

/-! ### Phases 3 and 5: simulation of the two machines -/

/-- A configuration of `M₁` as a configuration of the combined machine. A
halted configuration of `M₁` becomes the entry point of phase 4. -/
def bothEmb₁ (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₂ : ∀ k, List (M₂.Γ k)) (c : TM2.Cfg M₁.Γ M₁.Λ M₁.σ) :
    TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl false)) (fun l => Sum.inr (Sum.inr (Sum.inl l)))),
    (c.var, v₂, r), bothMkStk M₁ M₂ scr c.stk S₂⟩

/-- A configuration of `M₂` as a configuration of the combined machine. A
halted configuration of `M₂` becomes the entry point of phase 6. -/
def bothEmb₂ (v₁ : M₁.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (c : TM2.Cfg M₂.Γ M₂.Λ M₂.σ) :
    TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl true)) (fun l => Sum.inr (Sum.inr (Sum.inr l)))),
    (v₁, c.var, r), bothMkStk M₁ M₂ scr S₁ c.stk⟩

theorem both_stepAux_tr₁ (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₂ : ∀ k, List (M₂.Γ k)) (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ)
    (v : M₁.σ) (S : ∀ k, List (M₁.Γ k)) :
    TM2.stepAux (bothTr₁ M₁ M₂ q) (v, v₂, r) (bothMkStk M₁ M₂ scr S S₂) =
      bothEmb₁ v₂ r scr S₂ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [bothTr₁, both_update_mkStk_one] using ih _ _
  | peek k f q ih => simpa [bothTr₁] using ih _ _
  | pop k f q ih => simpa [bothTr₁, both_update_mkStk_one] using ih _ _
  | load f q ih => simpa [bothTr₁] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [bothTr₁, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem both_stepAux_tr₂ (v₁ : M₁.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ)
    (v : M₂.σ) (S : ∀ k, List (M₂.Γ k)) :
    TM2.stepAux (bothTr₂ M₁ M₂ q) (v₁, v, r) (bothMkStk M₁ M₂ scr S₁ S) =
      bothEmb₂ v₁ r scr S₁ (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [bothTr₂, both_update_mkStk_two] using ih _ _
  | peek k f q ih => simpa [bothTr₂] using ih _ _
  | pop k f q ih => simpa [bothTr₂, both_update_mkStk_two] using ih _ _
  | load f q ih => simpa [bothTr₂] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [bothTr₂, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem both_step_emb₁ (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₂ : ∀ k, List (M₂.Γ k)) (c c' : TM2.Cfg M₁.Γ M₁.Λ M₁.σ)
    (h : TM2.step M₁.m c = some c') :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) (bothEmb₁ v₂ r scr S₂ c) =
      some (bothEmb₁ v₂ r scr S₂ c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M₁.m l) v S) = some c' := h
    cases h'
    exact congrArg some (both_stepAux_tr₁ v₂ r scr S₂ (M₁.m l) v S)

theorem both_step_emb₂ (v₁ : M₁.σ) (r : Option (M₁.Γ M₁.k₀) × Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (c c' : TM2.Cfg M₂.Γ M₂.Λ M₂.σ)
    (h : TM2.step M₂.m c = some c') :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) (bothEmb₂ v₁ r scr S₁ c) =
      some (bothEmb₂ v₁ r scr S₁ c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M₂.m l) v S) = some c' := h
    cases h'
    exact congrArg some (both_stepAux_tr₂ v₁ r scr S₁ (M₂.m l) v S)

/-! ### Phase 1: move the input onto the scratch stack -/

theorem both_step_1_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool) (g : M₁.Γ M₁.k₀) (u : List (M₁.Γ M₁.k₀))
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl false), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ (g :: u)) S₂⟩ =
      some ⟨some (Sum.inl false), (v₁, v₂, some g, b),
        bothMkStk M₁ M₂ (g :: scr) (update S₁ M₁.k₀ u) S₂⟩ := by
  simp only [TM2.step, bothProg, TM2.stepAux, bothMkStk_one, update_self, List.head?_cons,
    Option.isNone_some, Bool.cond_false, List.tail_cons, both_update_mkStk_one,
    update_idem]
  refine congrArg some ((stepAux_pushOpt (Γ := bothΓ M₁ M₂) none
    (fun s : bothσ M₁ M₂ => s.2.2.1) _ (v₁, v₂, some g, b) _ g rfl).trans ?_)
  simp [TM2.stepAux, both_update_mkStk_scr]

theorem both_step_1_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl false), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ []) S₂⟩ =
      some ⟨some (Sum.inl true), (v₁, v₂, none, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ []) S₂⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_one]

theorem both_loop_1 (v₁ : M₁.σ) (v₂ : M₂.σ) (b : Option Bool × Option Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) (u : List (M₁.Γ M₁.k₀)) :
    ∀ (r : Option (M₁.Γ M₁.k₀)) (scr : List (M₁.Γ M₁.k₀)),
      ∃ r', (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[u.length]
          (some ⟨some (Sum.inl false), (v₁, v₂, r, b),
            bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ u) S₂⟩) =
        some ⟨some (Sum.inl false), (v₁, v₂, r', b),
          bothMkStk M₁ M₂ (u.reverse ++ scr) (update S₁ M₁.k₀ []) S₂⟩ := by
  induction u with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons g u ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some g) (g :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
        (some ⟨some (Sum.inl false), (v₁, v₂, r, b),
          bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ (g :: u)) S₂⟩) =
        some ⟨some (Sum.inl false), (v₁, v₂, some g, b),
          bothMkStk M₁ M₂ (g :: scr) (update S₁ M₁.k₀ u) S₂⟩ :=
      both_step_1_cons t o₁ o₂ w v₁ v₂ r b g u scr S₁ S₂
    rw [this, hr']
    simp

/-! ### Phase 2: copy the scratch stack onto both input stacks -/

theorem both_step_2_cons (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool) (g : M₁.Γ M₁.k₀)
    (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl true), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ (g :: scr) S₁ S₂⟩ =
      some ⟨some (Sum.inl true), (v₁, v₂, some g, b),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₀ (g :: S₁ M₁.k₀))
          (update S₂ M₂.k₀ (t g :: S₂ M₂.k₀))⟩ := by
  simp only [TM2.step, bothProg, TM2.stepAux, bothMkStk_scr, List.head?_cons,
    Option.isNone_some, Bool.cond_false, List.tail_cons, both_update_mkStk_scr]
  refine congrArg some ((stepAux_pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inl M₁.k₀))
    (fun s : bothσ M₁ M₂ => s.2.2.1) _ (v₁, v₂, some g, b) _ g rfl).trans ?_)
  refine (stepAux_pushOpt (Γ := bothΓ M₁ M₂) (some (Sum.inr M₂.k₀))
    (fun s : bothσ M₁ M₂ => s.2.2.1.map t) _ (v₁, v₂, some g, b) _ (t g) rfl).trans ?_
  simp [TM2.stepAux, both_update_mkStk_one, both_update_mkStk_two]

theorem both_step_2_nil (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀))
    (b : Option Bool × Option Bool)
    (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inl true), (v₁, v₂, r, b),
        bothMkStk M₁ M₂ [] S₁ S₂⟩ =
      some ⟨some (Sum.inr (Sum.inr (Sum.inl M₁.main))), (v₁, v₂, none, b),
        bothMkStk M₁ M₂ [] S₁ S₂⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_scr]

theorem both_loop_2 (v₁ : M₁.σ) (v₂ : M₂.σ) (b : Option Bool × Option Bool)
    (u : List (M₁.Γ M₁.k₀)) :
    ∀ (r : Option (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)),
      ∃ r', (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[u.length]
          (some ⟨some (Sum.inl true), (v₁, v₂, r, b), bothMkStk M₁ M₂ u S₁ S₂⟩) =
        some ⟨some (Sum.inl true), (v₁, v₂, r', b),
          bothMkStk M₁ M₂ [] (update S₁ M₁.k₀ (u.reverse ++ S₁ M₁.k₀))
            (update S₂ M₂.k₀ ((u.map t).reverse ++ S₂ M₂.k₀))⟩ := by
  induction u with
  | nil =>
    intro r S₁ S₂
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons g u ih =>
    intro r S₁ S₂
    obtain ⟨r', hr'⟩ := ih (some g) (update S₁ M₁.k₀ (g :: S₁ M₁.k₀))
      (update S₂ M₂.k₀ (t g :: S₂ M₂.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
        (some ⟨some (Sum.inl true), (v₁, v₂, r, b), bothMkStk M₁ M₂ (g :: u) S₁ S₂⟩) =
        some ⟨some (Sum.inl true), (v₁, v₂, some g, b),
          bothMkStk M₁ M₂ u (update S₁ M₁.k₀ (g :: S₁ M₁.k₀))
            (update S₂ M₂.k₀ (t g :: S₂ M₂.k₀))⟩ :=
      both_step_2_cons t o₁ o₂ w v₁ v₂ r b g u S₁ S₂
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Phases 4 and 6: collect the answers -/

theorem both_step_4 (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀)) (b₁ b₂ : Option Bool)
    (x : M₁.Γ M₁.k₁) (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inr (Sum.inl false)), (v₁, v₂, r, b₁, b₂),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₁ [x]) S₂⟩ =
      some ⟨some (Sum.inr (Sum.inr (Sum.inr M₂.main))), (v₁, v₂, r, some (o₁ x), b₂),
        bothMkStk M₁ M₂ scr (update S₁ M₁.k₁ []) S₂⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_one]

theorem both_step_6 (v₁ : M₁.σ) (v₂ : M₂.σ) (r : Option (M₁.Γ M₁.k₀)) (b₁ b₂ : Option Bool)
    (y : M₂.Γ M₂.k₁) (scr : List (M₁.Γ M₁.k₀)) (S₁ : ∀ k, List (M₁.Γ k))
    (S₂ : ∀ k, List (M₂.Γ k)) :
    TM2.step (bothProg M₁ M₂ t o₁ o₂ w) ⟨some (Sum.inr (Sum.inl true)), (v₁, v₂, r, b₁, b₂),
        bothMkStk M₁ M₂ scr S₁ (update S₂ M₂.k₁ [y])⟩ =
      some ⟨none, (v₁, v₂, none, none, none),
        bothMkStk M₁ M₂ scr S₁ (update S₂ M₂.k₁ [w b₁ (some (o₂ y))])⟩ := by
  simp [TM2.step, bothProg, TM2.stepAux, both_update_mkStk_two]

/-! ### Initial and halting configurations -/

theorem both_initList (inp : List (M₁.Γ M₁.k₀)) :
    initList (bothTM M₁ M₂ t o₁ o₂ w) inp =
      ⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩ := by
  refine (initList_eq (bothTM M₁ M₂ t o₁ o₂ w) inp).trans ?_
  show (⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, none, none, none),
    update (fun _ => []) (some (Sum.inl M₁.k₀)) inp⟩ :
      TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)) = _
  rw [← both_update_mkStk_one, bothMkStk_nil]
  rfl

theorem both_haltList (out : List (M₂.Γ M₂.k₁)) :
    haltList (bothTM M₁ M₂ t o₁ o₂ w) out =
      ⟨none, (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ out)⟩ := by
  refine (haltList_eq (bothTM M₁ M₂ t o₁ o₂ w) out).trans ?_
  show (⟨none, (M₁.initialState, M₂.initialState, none, none, none),
    update (fun _ => []) (some (Sum.inr M₂.k₁)) out⟩ :
      TM2.Cfg (bothΓ M₁ M₂) (bothΛ M₁ M₂) (bothσ M₁ M₂)) = _
  rw [← both_update_mkStk_two, bothMkStk_nil]
  rfl

/-! ### The whole run -/

/-- If `M₁` maps `inp` to the single symbol `x` in `n₁` steps and `M₂` maps
the translation of `inp` to the single symbol `y` in `n₂` steps, the combined
machine maps `inp` to the combined symbol. -/
theorem both_run (inp : List (M₁.Γ M₁.k₀)) (x : M₁.Γ M₁.k₁) (y : M₂.Γ M₂.k₁) (n₁ n₂ : ℕ)
    (out : List (M₂.Γ M₂.k₁)) (hout : out = [w (some (o₁ x)) (some (o₂ y))])
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ inp)) = some (haltList M₁ [x]))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ (inp.map t))) = some (haltList M₂ [y])) :
    (flip bind (bothTM M₁ M₂ t o₁ o₂ w).step)^[1 + (n₂ + (1 + (n₁ + (1 + (inp.length +
        (1 + inp.length))))))]
        (some (initList (bothTM M₁ M₂ t o₁ o₂ w) inp)) =
      some (haltList (bothTM M₁ M₂ t o₁ o₂ w) out) := by
  subst hout
  refine Eq.trans (congrArg (fun c => (flip bind (bothTM M₁ M₂ t o₁ o₂ w).step)^[1 + (n₂ +
    (1 + (n₁ + (1 + (inp.length + (1 + inp.length))))))] (some c)) (both_initList t o₁ o₂ w inp))
    (Eq.trans ?_ (congrArg some (both_haltList t o₁ o₂ w [w (some (o₁ x)) (some (o₂ y))]).symm))
  show (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[1 + (n₂ + (1 + (n₁ + (1 +
      (inp.length + (1 + inp.length))))))]
      (some ⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp) (fun _ => [])⟩) =
    some ⟨none, (M₁.initialState, M₂.initialState, none, none, none),
      bothMkStk M₁ M₂ [] (fun _ => [])
        (update (fun _ => []) M₂.k₁ [w (some (o₁ x)) (some (o₂ y))])⟩
  rw [initList_eq, haltList_eq] at h₁ h₂
  obtain ⟨r₁, hL1⟩ := both_loop_1 t o₁ o₂ w M₁.initialState M₂.initialState (none, none)
    (fun _ => []) (fun _ => []) inp none []
  rw [List.append_nil, update_nil_nil] at hL1
  have s₁ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inl false), (M₁.initialState, M₂.initialState, r₁, none, none),
        bothMkStk M₁ M₂ inp.reverse (fun _ => []) (fun _ => [])⟩) =
      some ⟨some (Sum.inl true), (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ inp.reverse (fun _ => []) (fun _ => [])⟩ := by
    have := both_step_1_nil t o₁ o₂ w M₁.initialState M₂.initialState r₁ (none, none)
      inp.reverse (fun _ => []) (fun _ => [])
    rw [update_nil_nil] at this
    exact this
  obtain ⟨r₂, hL2⟩ := both_loop_2 t o₁ o₂ w M₁.initialState M₂.initialState (none, none)
    inp.reverse none (fun _ => []) (fun _ => [])
  rw [List.length_reverse, List.reverse_reverse, List.append_nil, List.map_reverse,
    List.reverse_reverse, List.append_nil] at hL2
  have s₂ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inl true), (M₁.initialState, M₂.initialState, r₂, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp)
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inr (Sum.inl M₁.main))),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp)
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩ :=
    both_step_2_nil t o₁ o₂ w M₁.initialState M₂.initialState r₂ (none, none) _ _
  have hA : (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[n₁]
      (some ⟨some (Sum.inr (Sum.inr (Sum.inl M₁.main))),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₀ inp)
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inl false)),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ [x])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩ :=
    iterate_emb (TM2.step M₁.m) (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (bothEmb₁ M₂.initialState (none, none, none) [] (update (fun _ => []) M₂.k₀ (inp.map t)))
      (both_step_emb₁ t o₁ o₂ w M₂.initialState (none, none, none) []
        (update (fun _ => []) M₂.k₀ (inp.map t))) n₁ _ _ h₁
  have s₄ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inr (Sum.inl false)),
        (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (update (fun _ => []) M₁.k₁ [x])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inr (Sum.inr M₂.main))),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => [])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩ := by
    have := both_step_4 t o₁ o₂ w M₁.initialState M₂.initialState none none none x []
      (fun _ => []) (update (fun _ => []) M₂.k₀ (inp.map t))
    rw [update_nil_nil] at this
    exact this
  have hD : (flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w)))^[n₂]
      (some ⟨some (Sum.inr (Sum.inr (Sum.inr M₂.main))),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => [])
          (update (fun _ => []) M₂.k₀ (inp.map t))⟩) =
      some ⟨some (Sum.inr (Sum.inl true)),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ [y])⟩ :=
    iterate_emb (TM2.step M₂.m) (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (bothEmb₂ M₁.initialState (none, some (o₁ x), none) [] (fun _ => []))
      (both_step_emb₂ t o₁ o₂ w M₁.initialState (none, some (o₁ x), none) []
        (fun _ => [])) n₂ _ _ h₂
  have s₆ : flip bind (TM2.step (bothProg M₁ M₂ t o₁ o₂ w))
      (some ⟨some (Sum.inr (Sum.inl true)),
        (M₁.initialState, M₂.initialState, none, some (o₁ x), none),
        bothMkStk M₁ M₂ [] (fun _ => []) (update (fun _ => []) M₂.k₁ [y])⟩) =
      some ⟨none, (M₁.initialState, M₂.initialState, none, none, none),
        bothMkStk M₁ M₂ [] (fun _ => [])
          (update (fun _ => []) M₂.k₁ [w (some (o₁ x)) (some (o₂ y))])⟩ :=
    both_step_6 t o₁ o₂ w M₁.initialState M₂.initialState none (some (o₁ x)) none y []
      (fun _ => []) (fun _ => [])
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_one, hL1, s₁, hL2, s₂,
    hA, s₄, hD]
  exact s₆

/-- `both_run` in the form needed by `bothComputableInPolyTime`. -/
theorem both_evals {αΓ : Type} (e₁ : M₁.Γ M₁.k₀ ≃ αΓ) (e₂ : M₂.Γ M₂.k₀ ≃ αΓ)
    (p₁ : M₁.Γ M₁.k₁ ≃ Bool) (p₂ : M₂.Γ M₂.k₁ ≃ Bool) (op : Bool → Bool → Bool)
    (l : List αΓ) (b₁ b₂ : Bool) (n₁ n₂ : ℕ)
    (h₁ : (flip bind M₁.step)^[n₁] (some (initList M₁ (l.map e₁.invFun))) =
      some (haltList M₁ (List.map p₁.invFun (encodeBool b₁))))
    (h₂ : (flip bind M₂.step)^[n₂] (some (initList M₂ (l.map e₂.invFun))) =
      some (haltList M₂ (List.map p₂.invFun (encodeBool b₂)))) :
    (flip bind (bothTM M₁ M₂ (fun s => e₂.invFun (e₁ s)) p₁ p₂
        (fun a b => p₂.invFun (op (a.getD false) (b.getD false)))).step)^[1 + (n₂ + (1 + (n₁ +
          (1 + (l.length + (1 + l.length))))))]
        (some (initList (bothTM M₁ M₂ (fun s => e₂.invFun (e₁ s)) p₁ p₂
          (fun a b => p₂.invFun (op (a.getD false) (b.getD false)))) (l.map e₁.invFun))) =
      some (haltList (bothTM M₁ M₂ (fun s => e₂.invFun (e₁ s)) p₁ p₂
          (fun a b => p₂.invFun (op (a.getD false) (b.getD false))))
        (List.map p₂.invFun (encodeBool (op b₁ b₂)))) := by
  have h₂' : (flip bind M₂.step)^[n₂] (some (initList M₂
      ((l.map e₁.invFun).map (fun s => e₂.invFun (e₁ s))))) =
      some (haltList M₂ [p₂.invFun b₂]) := by
    rw [map_trans e₁ e₂ l]
    exact h₂
  have h₁' : (flip bind M₁.step)^[n₁] (some (initList M₁ (l.map e₁.invFun))) =
      some (haltList M₁ [p₁.invFun b₁]) := h₁
  have hout : List.map p₂.invFun (encodeBool (op b₁ b₂)) =
      [p₂.invFun (op ((some (p₁ (p₁.invFun b₁))).getD false)
        ((some (p₂ (p₂.invFun b₂))).getD false))] := by
    show [p₂.invFun (op b₁ b₂)] = _
    simp
  have := both_run (fun s => e₂.invFun (e₁ s)) p₁ p₂
    (fun a b => p₂.invFun (op (a.getD false) (b.getD false))) (l.map e₁.invFun)
    (p₁.invFun b₁) (p₂.invFun b₂) n₁ n₂ (List.map p₂.invFun (encodeBool (op b₁ b₂))) hout h₁' h₂'
  rw [List.length_map] at this
  exact this

/-- The step count of `both_run` is bounded by a polynomial in the input
length. -/
theorem both_time (q₁ q₂ : Polynomial ℕ) (N n₁ n₂ : ℕ) (h₁ : n₁ ≤ q₁.eval N)
    (h₂ : n₂ ≤ q₂.eval N) :
    1 + (n₂ + (1 + (n₁ + (1 + (N + (1 + N)))))) ≤
      (q₁ + q₂ + Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval N := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  omega

end

/-- Run two polynomial-time deciders on the same input and combine their
answer bits with `op`. -/
noncomputable def bothComputableInPolyTime {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (op : Bool → Bool → Bool)
    (hf : TM2ComputableInPolyTime ea encodeBool f) (hg : TM2ComputableInPolyTime ea encodeBool g) :
    TM2ComputableInPolyTime ea encodeBool (fun a => op (f a) (g a)) where
  tm := bothTM hf.tm hg.tm (fun s => hg.inputAlphabet.invFun (hf.inputAlphabet s))
    hf.outputAlphabet hg.outputAlphabet
    (fun a b => hg.outputAlphabet.invFun (op (a.getD false) (b.getD false)))
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := hg.outputAlphabet
  time := hf.time + hg.time + Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  outputsFun := fun a =>
    { steps := 1 + ((hg.outputsFun a).steps + (1 + ((hf.outputsFun a).steps +
        (1 + ((ea a).length + (1 + (ea a).length))))))
      evals_in_steps := both_evals hf.inputAlphabet hg.inputAlphabet hf.outputAlphabet
        hg.outputAlphabet op (ea a) (f a) (g a) _ _
        (hf.outputsFun a).evals_in_steps (hg.outputsFun a).evals_in_steps
      steps_le_m := both_time hf.time hg.time _ _ _ (hf.outputsFun a).steps_le_m
        (hg.outputsFun a).steps_le_m }

/-! ## A machine applied to the first component of a tagged pair -/

section

variable (M : FinTM2) (a : Bool → M.Γ M.k₀) (b : M.Γ M.k₁ → Bool)

/-- Stack alphabets. `none` is the io stack, `some none` is the scratch
stack, `some (some k)` is stack `k` of `M`. -/
abbrev pmΓ : Option (Option M.K) → Type
  | none => Bool ⊕ Bool
  | some none => Bool ⊕ Bool
  | some (some k) => M.Γ k

/-- Labels: `Sum.inl false`, `Sum.inl true`, `Sum.inr (Sum.inl false)` and
`Sum.inr (Sum.inl true)` are the loops of phases 1, 2, 4 and 5; the rest are
the labels of `M`. -/
abbrev pmΛ : Type := Bool ⊕ (Bool ⊕ M.Λ)

/-- Internal states: a state of `M` and a register for the symbol in transit. -/
abbrev pmσ : Type := M.σ × Option (Bool ⊕ Bool)

/-- The symbol held in the register (with an irrelevant default). -/
def pmSym (o : Option (Bool ⊕ Bool)) : Bool ⊕ Bool := o.getD (Sum.inl false)

/-- The bit of the symbol held in the register. -/
def pmBit (o : Option (Bool ⊕ Bool)) : Bool := (pmSym o).elim id id

/-- Whether the symbol held in the register is an instance symbol. -/
def pmLeft (o : Option (Bool ⊕ Bool)) : Bool := (pmSym o).isLeft

/-- A statement of `M`, relabelled; `halt` jumps to phase 4. -/
def pmTr : TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (pmΓ M) (pmΛ M) (pmσ M)
  | .push k f q => .push (some (some k)) (fun s => f s.1) (pmTr q)
  | .peek k f q => .peek (some (some k)) (fun s o => (f s.1 o, s.2)) (pmTr q)
  | .pop k f q => .pop (some (some k)) (fun s o => (f s.1 o, s.2)) (pmTr q)
  | .load f q => .load (fun s => (f s.1, s.2)) (pmTr q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (pmTr q₁) (pmTr q₂)
  | .goto f => .goto (fun s => Sum.inr (Sum.inr (f s.1)))
  | .halt => .goto (fun _ => Sum.inr (Sum.inl false))

/-- The program. -/
def pmProg : pmΛ M → TM2.Stmt (pmΓ M) (pmΛ M) (pmσ M)
  | Sum.inl false =>
    .pop none (fun s (o : Option (Bool ⊕ Bool)) => (s.1, o))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inl true)
        (.push (some none) (fun s => pmSym s.2) (.goto fun _ => Sum.inl false)))
  | Sum.inl true =>
    .pop (some none) (fun s (o : Option (Bool ⊕ Bool)) => (s.1, o))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inr (Sum.inr M.main))
        (.branch (fun s => pmLeft s.2)
          (.push (some (some M.k₀)) (fun s => a (pmBit s.2)) (.goto fun _ => Sum.inl true))
          (.push none (fun s => pmSym s.2) (.goto fun _ => Sum.inl true))))
  | Sum.inr (Sum.inl false) =>
    .pop (some (some M.k₁))
      (fun s (o : Option (M.Γ M.k₁)) => (s.1, o.map (fun g => Sum.inl (b g))))
      (.branch (fun s => s.2.isNone) (.goto fun _ => Sum.inr (Sum.inl true))
        (.push (some none) (fun s => pmSym s.2) (.goto fun _ => Sum.inr (Sum.inl false))))
  | Sum.inr (Sum.inl true) =>
    .pop (some none) (fun s (o : Option (Bool ⊕ Bool)) => (s.1, o))
      (.branch (fun s => s.2.isNone) .halt
        (.push none (fun s => pmSym s.2) (.goto fun _ => Sum.inr (Sum.inl true))))
  | Sum.inr (Sum.inr l) => pmTr M (M.m l)

/-- The machine. -/
def pmTM : FinTM2 where
  K := Option (Option M.K)
  kDecidableEq := inferInstance
  kFin := by
    letI := M.kFin
    exact inferInstance
  k₀ := none
  k₁ := none
  Γ := pmΓ M
  Λ := pmΛ M
  main := Sum.inl false
  ΛFin := by
    letI := M.ΛFin
    exact inferInstance
  σ := pmσ M
  initialState := (M.initialState, none)
  σFin := by
    letI := M.σFin
    exact inferInstance
  Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Bool))
  m := pmProg M a b

/-! ### Stacks -/

/-- The stacks of the machine, given the io stack, the scratch stack and the
stacks of `M`. -/
def pmMkStk (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) : ∀ k, List (pmΓ M k)
  | none => io
  | some none => scr
  | some (some k) => S k

variable {M}

@[simp] theorem pmMkStk_io (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    pmMkStk M io scr S none = io := rfl

@[simp] theorem pmMkStk_scr (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    pmMkStk M io scr S (some none) = scr := rfl

@[simp] theorem pmMkStk_main (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) (k : M.K) :
    pmMkStk M io scr S (some (some k)) = S k := rfl

theorem pm_update_io (io io' scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    update (pmMkStk M io scr S) none io' = pmMkStk M io' scr S := by
  funext k
  rcases k with _ | _ | k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem pm_update_scr (io scr scr' : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    update (pmMkStk M io scr S) (some none) scr' = pmMkStk M io scr' S := by
  funext k
  rcases k with _ | _ | k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

theorem pm_update_main (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) (k : M.K)
    (x : List (M.Γ k)) :
    update (pmMkStk M io scr S) (some (some k)) x = pmMkStk M io scr (update S k x) := by
  funext k'
  rcases k' with _ | _ | k'
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · by_cases h : k' = k
    · subst h
      show update (pmMkStk M io scr S) (some (some k')) x (some (some k')) = update S k' x k'
      rw [update_self, update_self]
    · have h' : (some (some k') : Option (Option M.K)) ≠ some (some k) := by simpa using h
      show update (pmMkStk M io scr S) (some (some k)) x (some (some k')) = update S k x k'
      rw [update_of_ne h', update_of_ne h]
      rfl

theorem pmMkStk_nil : pmMkStk M [] [] (fun _ => []) = fun _ => [] := by
  funext k
  rcases k with _ | _ | k <;> rfl

/-! ### Phase 3: simulation of `M` -/

/-- A configuration of `M` as a configuration of the machine. A halted
configuration of `M` becomes the entry point of phase 4. -/
def pmEmb (r : Option (Bool ⊕ Bool)) (io scr : List (Bool ⊕ Bool))
    (c : TM2.Cfg M.Γ M.Λ M.σ) : TM2.Cfg (pmΓ M) (pmΛ M) (pmσ M) :=
  ⟨some (c.l.elim (Sum.inr (Sum.inl false)) (fun l => Sum.inr (Sum.inr l))), (c.var, r),
    pmMkStk M io scr c.stk⟩

theorem pm_stepAux_tr (r : Option (Bool ⊕ Bool)) (io scr : List (Bool ⊕ Bool))
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (pmTr M q) (v, r) (pmMkStk M io scr S) = pmEmb r io scr (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => simpa [pmTr, pm_update_main] using ih _ _
  | peek k f q ih => simpa [pmTr] using ih _ _
  | pop k f q ih => simpa [pmTr, pm_update_main] using ih _ _
  | load f q ih => simpa [pmTr] using ih _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pmTr, TM2.stepAux]
    cases f v
    · simpa using ih₂ _ _
    · simpa using ih₁ _ _
  | goto f => rfl
  | halt => rfl

theorem pm_step_emb (r : Option (Bool ⊕ Bool)) (io scr : List (Bool ⊕ Bool))
    (c c' : TM2.Cfg M.Γ M.Λ M.σ) (h : TM2.step M.m c = some c') :
    TM2.step (pmProg M a b) (pmEmb r io scr c) = some (pmEmb r io scr c') := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => cases h
  | some l =>
    have h' : some (TM2.stepAux (M.m l) v S) = some c' := h
    cases h'
    exact congrArg some (pm_stepAux_tr r io scr (M.m l) v S)

/-! ### Phase 1: move the io stack onto the scratch stack -/

theorem pm_step_1_cons (v : M.σ) (r : Option (Bool ⊕ Bool)) (s : Bool ⊕ Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl false), (v, r), pmMkStk M (s :: io) scr S⟩ =
      some ⟨some (Sum.inl false), (v, some s), pmMkStk M io (s :: scr) S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io, pm_update_scr, pmSym]

theorem pm_step_1_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl false), (v, r), pmMkStk M [] scr S⟩ =
      some ⟨some (Sum.inl true), (v, none), pmMkStk M [] scr S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io]

theorem pm_loop_1 (v : M.σ) (S : ∀ k, List (M.Γ k)) (w : List (Bool ⊕ Bool)) :
    ∀ (r : Option (Bool ⊕ Bool)) (scr : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[w.length]
          (some ⟨some (Sum.inl false), (v, r), pmMkStk M w scr S⟩) =
        some ⟨some (Sum.inl false), (v, r'), pmMkStk M [] (w.reverse ++ scr) S⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons s w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some s) (s :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inl false), (v, r), pmMkStk M (s :: w) scr S⟩) =
        some ⟨some (Sum.inl false), (v, some s), pmMkStk M w (s :: scr) S⟩ :=
      pm_step_1_cons a b v r s w scr S
    rw [this, hr']
    simp

/-! ### Phase 2: distribute the scratch stack -/

theorem pm_step_2_inr (v : M.σ) (r : Option (Bool ⊕ Bool)) (d : Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl true), (v, r), pmMkStk M io (Sum.inr d :: scr) S⟩ =
      some ⟨some (Sum.inl true), (v, some (Sum.inr d)), pmMkStk M (Sum.inr d :: io) scr S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io, pm_update_scr, pmSym, pmLeft]

theorem pm_step_2_inl (v : M.σ) (r : Option (Bool ⊕ Bool)) (d : Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl true), (v, r), pmMkStk M io (Sum.inl d :: scr) S⟩ =
      some ⟨some (Sum.inl true), (v, some (Sum.inl d)),
        pmMkStk M io scr (update S M.k₀ (a d :: S M.k₀))⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr, pm_update_main, pmSym, pmLeft, pmBit]

theorem pm_step_2_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (io : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inl true), (v, r), pmMkStk M io [] S⟩ =
      some ⟨some (Sum.inr (Sum.inr M.main)), (v, none), pmMkStk M io [] S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr]

theorem pm_loop_2r (v : M.σ) (S : ∀ k, List (M.Γ k)) (rest : List (Bool ⊕ Bool))
    (c : List Bool) :
    ∀ (r : Option (Bool ⊕ Bool)) (io : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[c.length]
          (some ⟨some (Sum.inl true), (v, r), pmMkStk M io (c.map Sum.inr ++ rest) S⟩) =
        some ⟨some (Sum.inl true), (v, r'),
          pmMkStk M (c.reverse.map Sum.inr ++ io) rest S⟩ := by
  induction c with
  | nil => exact fun r io => ⟨r, rfl⟩
  | cons d c ih =>
    intro r io
    obtain ⟨r', hr'⟩ := ih (some (Sum.inr d)) (Sum.inr d :: io)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inl true), (v, r),
          pmMkStk M io (Sum.inr d :: (c.map Sum.inr ++ rest)) S⟩) =
        some ⟨some (Sum.inl true), (v, some (Sum.inr d)),
          pmMkStk M (Sum.inr d :: io) (c.map Sum.inr ++ rest) S⟩ :=
      pm_step_2_inr a b v r d io (c.map Sum.inr ++ rest) S
    rw [this, hr']
    simp

theorem pm_loop_2l (v : M.σ) (io rest : List (Bool ⊕ Bool)) (x : List Bool) :
    ∀ (r : Option (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[x.length]
          (some ⟨some (Sum.inl true), (v, r), pmMkStk M io (x.map Sum.inl ++ rest) S⟩) =
        some ⟨some (Sum.inl true), (v, r'),
          pmMkStk M io rest (update S M.k₀ ((x.map a).reverse ++ S M.k₀))⟩ := by
  induction x with
  | nil =>
    intro r S
    refine ⟨r, ?_⟩
    simp [update_eq_self]
  | cons d x ih =>
    intro r S
    obtain ⟨r', hr'⟩ := ih (some (Sum.inl d)) (update S M.k₀ (a d :: S M.k₀))
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply, List.map_cons, List.cons_append]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inl true), (v, r),
          pmMkStk M io (Sum.inl d :: (x.map Sum.inl ++ rest)) S⟩) =
        some ⟨some (Sum.inl true), (v, some (Sum.inl d)),
          pmMkStk M io (x.map Sum.inl ++ rest) (update S M.k₀ (a d :: S M.k₀))⟩ :=
      pm_step_2_inl a b v r d io (x.map Sum.inl ++ rest) S
    rw [this, hr']
    simp [update_idem, update_self]

/-! ### Phase 4: move `M`'s output onto the scratch stack, tagging -/

theorem pm_step_4_cons (v : M.σ) (r : Option (Bool ⊕ Bool)) (g : M.Γ M.k₁)
    (w : List (M.Γ M.k₁)) (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl false)), (v, r),
        pmMkStk M io scr (update S M.k₁ (g :: w))⟩ =
      some ⟨some (Sum.inr (Sum.inl false)), (v, some (Sum.inl (b g))),
        pmMkStk M io (Sum.inl (b g) :: scr) (update S M.k₁ w)⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr, pm_update_main, pmSym, update_idem]

theorem pm_step_4_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl false)), (v, r),
        pmMkStk M io scr (update S M.k₁ [])⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v, none),
        pmMkStk M io scr (update S M.k₁ [])⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_main]

theorem pm_loop_4 (v : M.σ) (io : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k))
    (w : List (M.Γ M.k₁)) :
    ∀ (r : Option (Bool ⊕ Bool)) (scr : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[w.length]
          (some ⟨some (Sum.inr (Sum.inl false)), (v, r),
            pmMkStk M io scr (update S M.k₁ w)⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v, r'),
          pmMkStk M io (((w.map b).map Sum.inl).reverse ++ scr) (update S M.k₁ [])⟩ := by
  induction w with
  | nil => exact fun r scr => ⟨r, rfl⟩
  | cons g w ih =>
    intro r scr
    obtain ⟨r', hr'⟩ := ih (some (Sum.inl (b g))) (Sum.inl (b g) :: scr)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inr (Sum.inl false)), (v, r),
          pmMkStk M io scr (update S M.k₁ (g :: w))⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (v, some (Sum.inl (b g))),
          pmMkStk M io (Sum.inl (b g) :: scr) (update S M.k₁ w)⟩ :=
      pm_step_4_cons a b v r g w io scr S
    rw [this, hr']
    simp

/-! ### Phase 5: move the scratch stack onto the io stack -/

theorem pm_step_5_cons (v : M.σ) (r : Option (Bool ⊕ Bool)) (s : Bool ⊕ Bool)
    (io scr : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl true)), (v, r),
        pmMkStk M io (s :: scr) S⟩ =
      some ⟨some (Sum.inr (Sum.inl true)), (v, some s), pmMkStk M (s :: io) scr S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_io, pm_update_scr, pmSym]

theorem pm_step_5_nil (v : M.σ) (r : Option (Bool ⊕ Bool))
    (io : List (Bool ⊕ Bool)) (S : ∀ k, List (M.Γ k)) :
    TM2.step (pmProg M a b) ⟨some (Sum.inr (Sum.inl true)), (v, r), pmMkStk M io [] S⟩ =
      some ⟨none, (v, none), pmMkStk M io [] S⟩ := by
  simp [TM2.step, pmProg, TM2.stepAux, pm_update_scr]

theorem pm_loop_5 (v : M.σ) (S : ∀ k, List (M.Γ k)) (u : List (Bool ⊕ Bool)) :
    ∀ (r : Option (Bool ⊕ Bool)) (io : List (Bool ⊕ Bool)),
      ∃ r', (flip bind (TM2.step (pmProg M a b)))^[u.length]
          (some ⟨some (Sum.inr (Sum.inl true)), (v, r), pmMkStk M io u S⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v, r'), pmMkStk M (u.reverse ++ io) [] S⟩ := by
  induction u with
  | nil => exact fun r io => ⟨r, rfl⟩
  | cons s u ih =>
    intro r io
    obtain ⟨r', hr'⟩ := ih (some s) (s :: io)
    refine ⟨r', ?_⟩
    rw [List.length_cons, iterate_succ_apply]
    have : flip bind (TM2.step (pmProg M a b))
        (some ⟨some (Sum.inr (Sum.inl true)), (v, r), pmMkStk M io (s :: u) S⟩) =
        some ⟨some (Sum.inr (Sum.inl true)), (v, some s), pmMkStk M (s :: io) u S⟩ :=
      pm_step_5_cons a b v r s io u S
    rw [this, hr']
    simp

/-! ### Initial and halting configurations -/

theorem pm_initList (w : List (Bool ⊕ Bool)) :
    initList (pmTM M a b) w =
      ⟨some (Sum.inl false), (M.initialState, none), pmMkStk M w [] (fun _ => [])⟩ := by
  refine (initList_eq (pmTM M a b) w).trans ?_
  show (⟨some (Sum.inl false), (M.initialState, none), update (fun _ => []) none w⟩ :
      TM2.Cfg (pmΓ M) (pmΛ M) (pmσ M)) = _
  rw [← pm_update_io [] w [] (fun _ => []), pmMkStk_nil]
  rfl

theorem pm_haltList (out : List (Bool ⊕ Bool)) :
    haltList (pmTM M a b) out =
      ⟨none, (M.initialState, none), pmMkStk M out [] (fun _ => [])⟩ := by
  refine (haltList_eq (pmTM M a b) out).trans ?_
  show (⟨none, (M.initialState, none), update (fun _ => []) none out⟩ :
      TM2.Cfg (pmΓ M) (pmΛ M) (pmσ M)) = _
  rw [← pm_update_io [] out [] (fun _ => []), pmMkStk_nil]
  rfl

theorem pm_encodePair_length (x c : List Bool) :
    (encodePair (x, c)).length = x.length + c.length := by
  simp [encodePair]

theorem pm_encodePair_reverse (x c : List Bool) :
    (encodePair (x, c)).reverse = c.reverse.map Sum.inr ++ x.reverse.map Sum.inl := by
  simp [encodePair]

/-! ### The whole run -/

/-- If `M` maps the translation of `x` to `mid` in `n` steps, the machine
maps the pair `(x, c)` to the pair `(mid.map b, c)`. -/
theorem pm_run (x c : List Bool) (mid : List (M.Γ M.k₁)) (n : ℕ)
    (hM : (flip bind M.step)^[n] (some (initList M (x.map a))) = some (haltList M mid))
    (w : List (Bool ⊕ Bool)) (hw : w = encodePair (x, c))
    (out : List (Bool ⊕ Bool)) (hout : out = encodePair (mid.map b, c)) :
    (flip bind (pmTM M a b).step)^[1 + (mid.length + (1 + (mid.length + (n + (1 + (x.length +
        (c.length + (1 + (x.length + c.length)))))))))]
        (some (initList (pmTM M a b) w)) =
      some (haltList (pmTM M a b) out) := by
  subst hw hout
  refine Eq.trans (congrArg (fun k => (flip bind (pmTM M a b).step)^[1 + (mid.length + (1 +
    (mid.length + (n + (1 + (x.length + (c.length + (1 + (x.length + c.length)))))))))] (some k))
    (pm_initList a b (encodePair (x, c))))
    (Eq.trans ?_ (congrArg some (pm_haltList a b (encodePair (mid.map b, c))).symm))
  show (flip bind (TM2.step (pmProg M a b)))^[1 + (mid.length + (1 + (mid.length + (n + (1 +
      (x.length + (c.length + (1 + (x.length + c.length)))))))))]
      (some ⟨some (Sum.inl false), (M.initialState, none),
        pmMkStk M (encodePair (x, c)) [] (fun _ => [])⟩) =
    some ⟨none, (M.initialState, none), pmMkStk M (encodePair (mid.map b, c)) [] (fun _ => [])⟩
  rw [initList_eq, haltList_eq] at hM
  obtain ⟨r₁, h1⟩ := pm_loop_1 a b M.initialState (fun _ => []) (encodePair (x, c)) none []
  rw [pm_encodePair_length, List.append_nil, pm_encodePair_reverse] at h1
  have s1 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inl false), (M.initialState, r₁),
        pmMkStk M [] (c.reverse.map Sum.inr ++ x.reverse.map Sum.inl) (fun _ => [])⟩) =
      some ⟨some (Sum.inl true), (M.initialState, none),
        pmMkStk M [] (c.reverse.map Sum.inr ++ x.reverse.map Sum.inl) (fun _ => [])⟩ :=
    pm_step_1_nil a b M.initialState r₁ _ _
  obtain ⟨r₂, h2⟩ := pm_loop_2r a b M.initialState (fun _ => []) (x.reverse.map Sum.inl)
    c.reverse none []
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at h2
  obtain ⟨r₃, h3⟩ := pm_loop_2l a b M.initialState (c.map Sum.inr) [] x.reverse r₂
    (fun _ => [])
  have e : (List.map a x.reverse).reverse = x.map a := by
    rw [List.map_reverse, List.reverse_reverse]
  rw [List.length_reverse, e] at h3
  simp only [List.append_nil] at h3
  have s2 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inl true), (M.initialState, r₃),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₀ (x.map a))⟩) =
      some ⟨some (Sum.inr (Sum.inr M.main)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₀ (x.map a))⟩ :=
    pm_step_2_nil a b M.initialState r₃ _ _
  have hA : (flip bind (TM2.step (pmProg M a b)))^[n]
      (some ⟨some (Sum.inr (Sum.inr M.main)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₀ (x.map a))⟩) =
      some ⟨some (Sum.inr (Sum.inl false)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) [] (update (fun _ => []) M.k₁ mid)⟩ :=
    iterate_emb (TM2.step M.m) (TM2.step (pmProg M a b))
      (pmEmb none (c.map Sum.inr) [])
      (pm_step_emb a b none (c.map Sum.inr) []) n _ _ hM
  obtain ⟨r₄, h4⟩ := pm_loop_4 a b M.initialState (c.map Sum.inr) (fun _ => []) mid none []
  rw [List.append_nil, update_nil_nil] at h4
  have s4 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inr (Sum.inl false)), (M.initialState, r₄),
        pmMkStk M (c.map Sum.inr) ((mid.map b).map Sum.inl).reverse (fun _ => [])⟩) =
      some ⟨some (Sum.inr (Sum.inl true)), (M.initialState, none),
        pmMkStk M (c.map Sum.inr) ((mid.map b).map Sum.inl).reverse (fun _ => [])⟩ := by
    have := pm_step_4_nil a b M.initialState r₄ (c.map Sum.inr)
      ((mid.map b).map Sum.inl).reverse (fun _ => [])
    rw [update_nil_nil] at this
    exact this
  obtain ⟨r₅, h5⟩ := pm_loop_5 a b M.initialState (fun _ => [])
    ((mid.map b).map Sum.inl).reverse none (c.map Sum.inr)
  rw [List.length_reverse, List.length_map, List.length_map, List.reverse_reverse] at h5
  have s5 : flip bind (TM2.step (pmProg M a b))
      (some ⟨some (Sum.inr (Sum.inl true)), (M.initialState, r₅),
        pmMkStk M ((mid.map b).map Sum.inl ++ c.map Sum.inr) [] (fun _ => [])⟩) =
      some ⟨none, (M.initialState, none),
        pmMkStk M ((mid.map b).map Sum.inl ++ c.map Sum.inr) [] (fun _ => [])⟩ :=
    pm_step_5_nil a b M.initialState r₅ _ _
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, iterate_add_apply, iterate_add_apply, iterate_add_apply,
    iterate_add_apply, iterate_one, h1, s1, h2, h3, s2,
    hA, h4, s4, h5]
  exact s5

/-- `pm_run` in the form needed by `pairMapComputableInPolyTime`. -/
theorem pm_evals (ei : M.Γ M.k₀ ≃ Bool) (eo : M.Γ M.k₁ ≃ Bool) (x c y : List Bool) (n : ℕ)
    (hM : (flip bind M.step)^[n] (some (initList M (List.map ei.invFun x))) =
      some (haltList M (List.map eo.invFun y)))
    (w : List (Bool ⊕ Bool)) (hw : w = encodePair (x, c))
    (out : List (Bool ⊕ Bool)) (hout : out = encodePair (y, c)) :
    (flip bind (pmTM M ei.invFun (fun g => eo g)).step)^[1 + (y.length + (1 + (y.length +
        (n + (1 + (x.length + (c.length + (1 + (x.length + c.length)))))))))]
        (some (initList (pmTM M ei.invFun (fun g => eo g)) w)) =
      some (haltList (pmTM M ei.invFun (fun g => eo g)) out) := by
  have hy : (List.map eo.invFun y).map (fun g => eo g) = y := by
    rw [List.map_map]
    simp
  have := pm_run ei.invFun (fun g => eo g) x c (List.map eo.invFun y) n hM w hw out
    (by rw [hy]; exact hout)
  rw [List.length_map] at this
  exact this

/-- The step count of `pm_run` is bounded by a polynomial in the length of
the encoded pair. -/
theorem pm_steps_le (inp : List (M.Γ M.k₀)) (mid : List (M.Γ M.k₁)) (n : ℕ)
    (h : (flip bind M.step)^[n] (some (initList M inp)) = some (haltList M mid))
    (p : Polynomial ℕ) (N c ℓ wl : ℕ) (hN : inp.length = N) (hℓ : mid.length = ℓ)
    (hn : n ≤ p.eval N) (hwl : wl = N + c) :
    1 + (ℓ + (1 + (ℓ + (n + (1 + (N + (c + (1 + (N + c))))))))) ≤
      (p + Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound M) * p) +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 4).eval wl := by
  have h₁ := output_length M inp mid n h
  rw [hN, hℓ] at h₁
  subst hwl
  have h₂ : p.eval N ≤ p.eval (N + c) := eval_mono p (Nat.le_add_right _ _)
  have h₃ : pushBound M * n ≤ pushBound M * p.eval (N + c) :=
    Nat.mul_le_mul_left _ (le_trans hn h₂)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  generalize pushBound M * Polynomial.eval (N + c) p = z at *
  generalize pushBound M * n = z' at *
  omega

theorem pm_wlen (xc : List Bool × List Bool) :
    (encodePair xc).length = xc.1.length + xc.2.length := by
  simp [encodePair]

end

/-- Apply a polynomial-time map to the first component of a tagged pair,
keeping the second component. -/
noncomputable def pairMapComputableInPolyTime {r : List Bool → List Bool}
    (hr : TM2ComputableInPolyTime encodeBits encodeBits r) :
    TM2ComputableInPolyTime encodePair encodePair
      (fun xc : List Bool × List Bool => (r xc.1, xc.2)) where
  tm := pmTM hr.tm hr.inputAlphabet.invFun (fun g => hr.outputAlphabet g)
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl (Bool ⊕ Bool)
  time := hr.time + Polynomial.C 2 * (Polynomial.X + Polynomial.C (pushBound hr.tm) * hr.time) +
    Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  outputsFun := fun xc =>
    { steps := 1 + ((r xc.1).length + (1 + ((r xc.1).length + ((hr.outputsFun xc.1).steps +
        (1 + (xc.1.length + (xc.2.length + (1 + (xc.1.length + xc.2.length)))))))))
      evals_in_steps := pm_evals hr.inputAlphabet hr.outputAlphabet xc.1 xc.2 (r xc.1) _
        (hr.outputsFun xc.1).evals_in_steps _ (List.map_id _) _ (List.map_id _)
      steps_le_m := pm_steps_le _ _ _ (hr.outputsFun xc.1).evals_in_steps hr.time _ _ _ _
        (List.length_map _) (List.length_map _) (hr.outputsFun xc.1).steps_le_m (pm_wlen xc) }

end

section

open Turing Computability

section

/-! ## Finite-state transducers -/

/-- Output of a deterministic finite-state transducer with transition/output
function `δ` and end-of-input output `fin`, started in state `s`. -/
def trRun {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) : S → List A → List B
  | s, [] => fin s
  | s, a :: l => (δ s a).2 ++ trRun δ fin (δ s a).1 l

/-! ### Finite-state transducers are computable in linear time -/

section Transducer

open StateTransition Function

/-- The three stacks of the transducer machine. -/
inductive TrK
  | inp | scr | out
  deriving DecidableEq

instance : Fintype TrK :=
  ⟨{.inp, .scr, .out}, fun k => by cases k <;> simp⟩

/-- The three phases of the transducer machine. -/
inductive TrL
  | read | emit | move
  deriving DecidableEq

instance : Fintype TrL :=
  ⟨{.read, .emit, .move}, fun k => by cases k <;> simp⟩

/-- Scratch symbols: letter number `i` of the emission of state `s` on `o`. -/
abbrev TrI (A S : Type) (c : ℕ) : Type := S × Option A × Fin (c + 1)

/-- Stack alphabets. -/
abbrev trΓ (A B S : Type) (c : ℕ) : TrK → Type
  | .inp => A
  | .scr => TrI A S c
  | .out => B

/-- Internal states: transducer state, last input letter, emission counter,
last scratch symbol. -/
abbrev Trσ (A S : Type) (c : ℕ) : Type := S × Option A × Fin (c + 1) × Option (TrI A S c)

variable {A B S : Type} (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) (c : ℕ)

/-- The emission of state `s` on input letter `o` (`none` is end of input). -/
def trEm (s : S) : Option A → List B
  | some a => (δ s a).2
  | none => fin s

/-- The next state. -/
def trNx (s : S) : Option A → S
  | some a => (δ s a).1
  | none => s

/-- The output letter denoted by a scratch symbol. -/
def trDec (x : TrI A S c) : Option B := (trEm δ fin x.1 x.2.1)[x.2.2.val]?

/-- The program. -/
noncomputable def trProg : TrL → TM2.Stmt (trΓ A B S c) TrL (Trσ A S c)
  | .read =>
    .pop .inp (fun v (o : Option A) => (v.1, o, 0, v.2.2.2)) (.goto fun _ => .emit)
  | .emit =>
    .branch (fun v => decide (v.2.2.1.val < (trEm δ fin v.1 v.2.1).length))
      (.push .scr (fun v => (v.1, v.2.1, v.2.2.1))
        (.load (fun v => (v.1, v.2.1, v.2.2.1 + 1, v.2.2.2)) (.goto fun _ => .emit)))
      (.branch (fun v => v.2.1.isNone) (.goto fun _ => .move)
        (.load (fun v => (trNx δ v.1 v.2.1, none, 0, v.2.2.2)) (.goto fun _ => .read)))
  | .move =>
    .pop .scr (fun v (o : Option (TrI A S c)) => (v.1, v.2.1, v.2.2.1, o))
      (.branch (fun v => v.2.2.2.isNone) (.load (fun _ => (s₀, none, 0, none)) .halt)
        (pushOpt (Γ := trΓ A B S c) .out (fun v => v.2.2.2.bind (trDec δ fin c))
          (.goto fun _ => .move)))

/-- The transducer machine. -/
noncomputable def trTM [Fintype A] [Fintype S] : FinTM2 where
  K := TrK
  k₀ := .inp
  k₁ := .out
  Γ := trΓ A B S c
  Λ := TrL
  main := .read
  σ := Trσ A S c
  initialState := (s₀, none, 0, none)
  Γk₀Fin := inferInstanceAs (Fintype A)
  m := trProg δ fin s₀ c

/-- The three stacks, given their contents. -/
def trStk (i : List A) (L : List (TrI A S c)) (o : List B) : ∀ k, List (trΓ A B S c k)
  | .inp => i
  | .scr => L
  | .out => o

theorem trStk_inp (i i' : List A) (L : List (TrI A S c)) (o : List B) :
    update (trStk c i L o) .inp i' = trStk c i' L o := by
  funext k
  cases k
  · exact update_self ..
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..

theorem trStk_scr (i : List A) (L L' : List (TrI A S c)) (o : List B) :
    update (trStk c i L o) .scr L' = trStk c i L' o := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_self ..
  · exact update_of_ne (by simp) ..

theorem trStk_out (i : List A) (L : List (TrI A S c)) (o o' : List B) :
    update (trStk c i L o) .out o' = trStk c i L o' := by
  funext k
  cases k
  · exact update_of_ne (by simp) ..
  · exact update_of_ne (by simp) ..
  · exact update_self ..

/-! ### Single steps -/

section Steps

variable (s : S) (o : Option A) (i : Fin (c + 1)) (r : Option (TrI A S c))
  (inp : List A) (L : List (TrI A S c)) (out : List B)

theorem tr_step_read :
    TM2.step (trProg δ fin s₀ c) ⟨some .read, (s, o, i, r), trStk c inp L out⟩ =
      some ⟨some .emit, (s, inp.head?, 0, r), trStk c inp.tail L out⟩ := by
  simp [trProg, trStk, trStk_inp]

theorem tr_step_emit_push (h : i.val < (trEm δ fin s o).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, o, i, r), trStk c inp L out⟩ =
      some ⟨some .emit, (s, o, i + 1, r), trStk c inp ((s, o, i) :: L) out⟩ := by
  simp [trProg, trStk, trStk_scr, h]

theorem tr_step_emit_next (a : A) (h : ¬ i.val < (trEm δ fin s (some a)).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, some a, i, r), trStk c inp L out⟩ =
      some ⟨some .read, ((δ s a).1, none, 0, r), trStk c inp L out⟩ := by
  simp [trProg, h, trNx]

theorem tr_step_emit_end (h : ¬ i.val < (trEm δ fin s none).length) :
    TM2.step (trProg δ fin s₀ c) ⟨some .emit, (s, none, i, r), trStk c inp L out⟩ =
      some ⟨some .move, (s, none, i, r), trStk c inp L out⟩ := by
  simp [trProg, h]

theorem tr_step_move_cons (x : TrI A S c) (b : B) (h : trDec δ fin c x = some b) :
    TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp (x :: L) out⟩ =
      some ⟨some .move, (s, o, i, some x), trStk c inp L (b :: out)⟩ := by
  have e : TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp (x :: L) out⟩ =
      some (TM2.stepAux (pushOpt (Γ := trΓ A B S c) (Λ := TrL) TrK.out
        (fun v : Trσ A S c => v.2.2.2.bind (trDec δ fin c)) (.goto fun _ => TrL.move))
        (s, o, i, some x) (trStk c inp L out)) := by
    simp [trProg, trStk, trStk_scr]
  rw [e, stepAux_pushOpt _ _ _ _ _ b (by simpa using h)]
  simp [trStk, trStk_out]

theorem tr_step_move_nil :
    TM2.step (trProg δ fin s₀ c) ⟨some .move, (s, o, i, r), trStk c inp [] out⟩ =
      some ⟨none, (s₀, none, 0, none), trStk c inp [] out⟩ := by
  simp [trProg, trStk, trStk_scr]

end Steps

/-! ### Loops -/

/-- The emission loop: push the remaining letters of the current emission. -/
theorem tr_emit_loop (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (s : S) (o : Option A)
    (r : Option (TrI A S c)) (inp : List A) (out : List B) (m : ℕ) :
    ∀ (i : Fin (c + 1)) (L : List (TrI A S c)) (bs : List B),
      i.val + m = (trEm δ fin s o).length → L.map (trDec δ fin c) = bs.map some →
      ∃ (i' : Fin (c + 1)) (L' : List (TrI A S c)),
        Reach (TM2.step (trProg δ fin s₀ c)) m
          ⟨some .emit, (s, o, i, r), trStk c inp L out⟩
          ⟨some .emit, (s, o, i', r), trStk c inp L' out⟩ ∧
        ¬ i'.val < (trEm δ fin s o).length ∧
        L'.map (trDec δ fin c) =
          (((trEm δ fin s o).drop i.val).reverse ++ bs).map some := by
  induction m with
  | zero =>
    intro i L bs hi hL
    refine ⟨i, L, Reach.refl _ _, by omega, ?_⟩
    rw [List.drop_of_length_le (by omega)]
    simpa using hL
  | succ m ih =>
    intro i L bs hi hL
    have hlt : i.val < (trEm δ fin s o).length := by omega
    have hc' := hc s o
    have hv : (i + 1).val = i.val + 1 :=
      Fin.val_add_one_of_lt (Fin.lt_def.mpr (by simp [Fin.last]; omega))
    have hd : trDec δ fin c (s, o, i) = some ((trEm δ fin s o)[i.val]) := by
      simp [trDec, hlt]
    obtain ⟨i', L', hR, hi', hL'⟩ := ih (i + 1) ((s, o, i) :: L)
      ((trEm δ fin s o)[i.val] :: bs) (by omega) (by simp [hd, hL])
    refine ⟨i', L', ?_, hi', ?_⟩
    · have h := Reach.head (tr_step_emit_push δ fin s₀ c s o i r inp L out hlt) hR
      exact h
    · have hdr : ((trEm δ fin s o).drop i.val).reverse =
          ((trEm δ fin s o).drop (i.val + 1)).reverse ++ [(trEm δ fin s o)[i.val]] := by
        rw [List.drop_eq_getElem_cons hlt, List.reverse_cons]
      rw [hL', hv, hdr, List.append_assoc]
      rfl

/-- Reading the whole input. -/
theorem tr_read_loop (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (r : Option (TrI A S c))
    (l : List A) :
    ∀ (s : S) (o : Option A) (i : Fin (c + 1)) (L : List (TrI A S c)) (bs : List B),
      L.map (trDec δ fin c) = bs.map some →
      ∃ (s' : S) (i' : Fin (c + 1)) (L' : List (TrI A S c)),
        Reach (TM2.step (trProg δ fin s₀ c)) ((trRun δ fin s l).length + 2 * l.length + 2)
          ⟨some .read, (s, o, i, r), trStk c l L ([] : List B)⟩
          ⟨some .move, (s', none, i', r), trStk c [] L' []⟩ ∧
        L'.map (trDec δ fin c) = ((trRun δ fin s l).reverse ++ bs).map some := by
  induction l with
  | nil =>
    intro s o i L bs hL
    obtain ⟨i', L', hR, hi', hL'⟩ := tr_emit_loop δ fin s₀ c hc s none r [] []
      (trEm δ fin s none).length 0 L bs (by simp) hL
    refine ⟨s, i', L', ?_, ?_⟩
    · have h := Reach.head (tr_step_read δ fin s₀ c s o i r [] L [])
        (hR.trans (Reach.single (tr_step_emit_end δ fin s₀ c s i' r [] L' [] hi')))
      have e : (trRun δ fin s ([] : List A)).length + 2 * ([] : List A).length + 2 =
          (trEm δ fin s none).length + 1 + 1 := rfl
      rw [e]
      exact h
    · simpa [trRun, trEm] using hL'
  | cons a l ih =>
    intro s o i L bs hL
    obtain ⟨i₁, L₁, hR₁, hi₁, hL₁⟩ := tr_emit_loop δ fin s₀ c hc s (some a) r l []
      (trEm δ fin s (some a)).length 0 L bs (by simp) hL
    obtain ⟨s', i', L', hR₂, hL'⟩ := ih (δ s a).1 none 0 L₁ _ hL₁
    refine ⟨s', i', L', ?_, ?_⟩
    · have h := Reach.head (tr_step_read δ fin s₀ c s o i r (a :: l) L [])
        ((hR₁.trans (Reach.single (tr_step_emit_next δ fin s₀ c s i₁ r l L₁ [] a hi₁))).trans
          hR₂)
      have e : (trRun δ fin s (a :: l)).length + 2 * (a :: l).length + 2 =
          (trEm δ fin s (some a)).length + 1 +
            ((trRun δ fin (δ s a).1 l).length + 2 * l.length + 2) + 1 := by
        simp only [trRun, trEm, List.length_append, List.length_cons]
        omega
      rw [e]
      exact h
    · rw [hL']
      simp [trRun, trEm]

/-- Moving the scratch stack to the output stack. -/
theorem tr_move_loop (s : S) (o : Option A) (i : Fin (c + 1)) (inp : List A)
    (L : List (TrI A S c)) :
    ∀ (r : Option (TrI A S c)) (bs out : List B), L.map (trDec δ fin c) = bs.map some →
      ∃ r', Reach (TM2.step (trProg δ fin s₀ c)) L.length
        ⟨some .move, (s, o, i, r), trStk c inp L out⟩
        ⟨some .move, (s, o, i, r'), trStk c inp [] (bs.reverse ++ out)⟩ := by
  induction L with
  | nil =>
    intro r bs out hL
    cases bs with
    | nil => exact ⟨r, Reach.refl _ _⟩
    | cons b bs => simp at hL
  | cons x L ih =>
    intro r bs out hL
    cases bs with
    | nil => simp at hL
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨r', hR⟩ := ih (some x) bs (b :: out) hL.2
      refine ⟨r', ?_⟩
      have h := Reach.head (tr_step_move_cons δ fin s₀ c s o i r inp L out x b hL.1) hR
      simpa using h

/-! ### The whole run -/

theorem tr_initList [Fintype A] [Fintype S] (l : List A) :
    initList (trTM δ fin s₀ c) l =
      ⟨some TrL.read, (s₀, none, 0, none), trStk c l [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem tr_haltList [Fintype A] [Fintype S] (out : List B) :
    haltList (trTM δ fin s₀ c) out =
      ⟨none, (s₀, none, 0, none), trStk c [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem tr_run [Fintype A] [Fintype S] (hc : ∀ s o, (trEm δ fin s o).length ≤ c)
    (l : List A) :
    (flip bind (trTM δ fin s₀ c).step)^[2 * (trRun δ fin s₀ l).length + 2 * l.length + 3]
        (some (initList (trTM δ fin s₀ c) l)) =
      some (haltList (trTM δ fin s₀ c) (trRun δ fin s₀ l)) := by
  have hh := tr_haltList δ fin s₀ c (trRun δ fin s₀ l)
  rw [tr_initList]
  obtain ⟨s', i', L', hR₁, hL'⟩ := tr_read_loop δ fin s₀ c hc none l s₀ none 0 [] [] rfl
  rw [List.append_nil] at hL'
  obtain ⟨r', hR₂⟩ := tr_move_loop δ fin s₀ c s' none i' [] L' none _ [] hL'
  have hlen : L'.length = (trRun δ fin s₀ l).length := by
    have := congrArg List.length hL'
    simpa using this
  rw [List.reverse_reverse, List.append_nil, hlen] at hR₂
  have key := (hR₁.trans hR₂).trans
    (Reach.single (tr_step_move_nil δ fin s₀ c s' none i' r' [] (trRun δ fin s₀ l)))
  have e : 2 * (trRun δ fin s₀ l).length + 2 * l.length + 3 =
      (trRun δ fin s₀ l).length + 2 * l.length + 2 + (trRun δ fin s₀ l).length + 1 := by
    omega
  rw [e]
  have key' : (flip bind (TM2.step (trProg δ fin s₀ c)))^[_] (some _) = some _ := key
  exact key'.trans (congrArg some hh.symm)

theorem tr_out_length (hc : ∀ s o, (trEm δ fin s o).length ≤ c) (l : List A) :
    ∀ s, (trRun δ fin s l).length ≤ c * (l.length + 1) := by
  induction l with
  | nil =>
    intro s
    have := hc s none
    simpa [trRun, trEm] using this
  | cons a l ih =>
    intro s
    have h₁ := hc s (some a)
    have h₂ := ih (δ s a).1
    simp only [trRun, List.length_append, List.length_cons]
    simp only [trEm] at h₁
    have : c * (l.length + 1 + 1) = c * (l.length + 1) + c := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The emission bound: the longest emission. -/
noncomputable def trC [Fintype A] [Fintype S] : ℕ :=
  Finset.univ.sup fun p : S × Option A => (trEm δ fin p.1 p.2).length

theorem trC_spec [Fintype A] [Fintype S] (s : S) (o : Option A) :
    (trEm δ fin s o).length ≤ trC δ fin :=
  Finset.le_sup (f := fun p : S × Option A => (trEm δ fin p.1 p.2).length)
    (Finset.mem_univ (s, o))

theorem tr_time (c n m : ℕ) (h : m ≤ c * (n + 1)) :
    2 * m + 2 * n + 3 ≤
      (Polynomial.C (2 + 2 * c) * Polynomial.X + Polynomial.C (3 + 2 * c) :
        Polynomial ℕ).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have : c * (n + 1) = c * n + c := by rw [Nat.mul_add, Nat.mul_one]
  have h₂ : (2 + 2 * c) * n = 2 * n + 2 * (c * n) := by rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem tr_outputs [Fintype A] [Fintype S] (l : List A) :
    Nonempty (TM2OutputsInTime (trTM δ fin s₀ (trC δ fin)) l (some (trRun δ fin s₀ l))
      ((Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin) :
        Polynomial ℕ).eval l.length)) :=
  ⟨⟨⟨_, tr_run δ fin s₀ (trC δ fin) (trC_spec δ fin) l⟩,
    tr_time _ _ _ (tr_out_length δ fin (trC δ fin) (trC_spec δ fin) l s₀)⟩⟩

theorem tr_outputs' {α : Type} [Fintype A] [Fintype S] (ea : α → List A) (a : α) :
    Nonempty (TM2OutputsInTime (trTM δ fin s₀ (trC δ fin))
      (List.map (Equiv.refl A).invFun (ea a))
      (some (List.map (Equiv.refl B).invFun (id (trRun δ fin s₀ (ea a)))))
      ((Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin) :
        Polynomial ℕ).eval (ea a).length)) := by
  have e1 : List.map (Equiv.refl A).invFun (ea a) = ea a := by simp
  have e2 : List.map (Equiv.refl B).invFun (id (trRun δ fin s₀ (ea a))) =
      trRun δ fin s₀ (ea a) := by simp
  have h := (tr_outputs δ fin s₀ (ea a)).some
  exact ⟨e1.symm ▸ e2.symm ▸ h⟩

end Transducer

/-- A function computed by a deterministic finite-state transducer is
computable in polynomial (linear) time. -/
noncomputable def transducerComputable {α A B S : Type} [Fintype A] [Fintype S] (ea : α → List A)
    (δ : S → A → S × List B) (fin : S → List B) (s₀ : S) :
    TM2ComputableInPolyTime ea (id : List B → List B) (fun a => trRun δ fin s₀ (ea a)) where
  tm := trTM δ fin s₀ (trC δ fin)
  inputAlphabet := Equiv.refl A
  outputAlphabet := Equiv.refl B
  time := Polynomial.C (2 + 2 * trC δ fin) * Polynomial.X + Polynomial.C (3 + 2 * trC δ fin)
  outputsFun a := (tr_outputs' δ fin s₀ ea a).some

end

end

section

open Turing Computability

section

open StateTransition Function

/-! ## The parser -/

/-- The parser of the statement of the step, as a definition. -/
noncomputable def parse : List Bool → Bool → Option (List Bool × List Bool) :=
  List.rec (fun _ => none) (fun b t rest data =>
    if data then (rest false).map (fun r => (b :: r.1, r.2))
    else if b then rest true else some ([], t))

theorem parse_nil (d : Bool) : parse [] d = none := rfl

theorem parse_cons_true (b : Bool) (t : List Bool) :
    parse (b :: t) true = (parse t false).map (fun r => (b :: r.1, r.2)) := rfl

theorem parse_true_cons (t : List Bool) : parse (true :: t) false = parse t true := rfl

theorem parse_false_cons (t : List Bool) : parse (false :: t) false = some ([], t) := rfl

/-- A successful parse inverts the self-delimiting code. -/
theorem parse_sound (t : List Bool) : ∀ v p,
    (parse t false = some (v, p) → t = encodeBitsWithEnd v ++ p) ∧
    (parse t true = some (v, p) → true :: t = encodeBitsWithEnd v ++ p) := by
  induction t with
  | nil =>
    intro v p
    constructor <;> intro h <;> rw [parse_nil] at h <;> cases h
  | cons b t ih =>
    intro v p
    constructor
    · cases b with
      | true =>
        rw [parse_true_cons]
        exact (ih v p).2
      | false =>
        rw [parse_false_cons]
        intro h
        cases h
        rfl
    · rw [parse_cons_true]
      intro h
      cases hr : parse t false with
      | none =>
        rw [hr] at h
        cases h
      | some r =>
        rw [hr] at h
        obtain ⟨u, z⟩ := r
        cases h
        rw [(ih u z).1 hr]
        rfl

/-! ## Tagged lists and padded zips -/

/-- Forget the tag. -/
def untag : Bool ⊕ Bool → Bool := Sum.elim id id

/-- The left symbols of a tagged list. -/
def lf (L : List (Bool ⊕ Bool)) : List Bool := (L.filter Sum.isLeft).map untag

/-- The right symbols of a tagged list. -/
def rt (L : List (Bool ⊕ Bool)) : List Bool := (L.filter (fun s => !Sum.isLeft s)).map untag

theorem lf_nil : lf [] = [] := rfl
theorem rt_nil : rt [] = [] := rfl
theorem lf_inl (b : Bool) (L : List (Bool ⊕ Bool)) : lf (Sum.inl b :: L) = b :: lf L := rfl
theorem lf_inr (b : Bool) (L : List (Bool ⊕ Bool)) : lf (Sum.inr b :: L) = lf L := rfl
theorem rt_inl (b : Bool) (L : List (Bool ⊕ Bool)) : rt (Sum.inl b :: L) = rt L := rfl
theorem rt_inr (b : Bool) (L : List (Bool ⊕ Bool)) : rt (Sum.inr b :: L) = b :: rt L := rfl

theorem lf_append (L L' : List (Bool ⊕ Bool)) : lf (L ++ L') = lf L ++ lf L' := by
  simp [lf]

theorem rt_append (L L' : List (Bool ⊕ Bool)) : rt (L ++ L') = rt L ++ rt L' := by
  simp [rt]

theorem lf_map_inl (l : List Bool) : lf (l.map Sum.inl) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, lf_inl, ih]

theorem lf_map_inr (l : List Bool) : lf (l.map Sum.inr) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, lf_inr, ih]

theorem rt_map_inl (l : List Bool) : rt (l.map Sum.inl) = [] := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, rt_inl, ih]

theorem rt_map_inr (l : List Bool) : rt (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, rt_inr, ih]

theorem filter_left (L : List (Bool ⊕ Bool)) : L.filter Sum.isLeft = (lf L).map Sum.inl := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rcases s with b | b
    · rw [lf_inl, List.map_cons, ← ih]; rfl
    · rw [lf_inr, ← ih]; rfl

theorem filter_right (L : List (Bool ⊕ Bool)) :
    L.filter (fun s => !Sum.isLeft s) = (rt L).map Sum.inr := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rcases s with b | b
    · rw [rt_inl, ← ih]; rfl
    · rw [rt_inr, List.map_cons, ← ih]; rfl

/-- The zip of two lists, the shorter one padded with `none`. -/
def zipPad {G : Type} : List G → List G → List (Option G × Option G)
  | [], [] => []
  | a :: as, [] => (some a, none) :: zipPad as []
  | [], b :: bs => (none, some b) :: zipPad [] bs
  | a :: as, b :: bs => (some a, some b) :: zipPad as bs

theorem zipPad_length_le {G : Type} (a : List G) :
    ∀ b : List G, (zipPad a b).length ≤ a.length + b.length := by
  induction a with
  | nil =>
    intro b
    induction b with
    | nil => simp [zipPad]
    | cons y b ih => simp only [zipPad, List.length_cons]; omega
  | cons x a ih =>
    intro b
    cases b with
    | nil => have := ih []; simp only [zipPad, List.length_cons, List.length_nil] at *; omega
    | cons y b => have := ih b; simp only [zipPad, List.length_cons] at *; omega

/-- Some position carries two different untagged entries. -/
def neP (p : Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) : Bool :=
  decide (p.1.map untag ≠ p.2.map untag)

/-- Some position carries a second entry different from the first. -/
def pfP (p : Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) : Bool :=
  p.2.isSome && decide (p.1.map untag ≠ p.2.map untag)

theorem zip_any_ne (a : List (Bool ⊕ Bool)) : ∀ b : List (Bool ⊕ Bool),
    (zipPad a b).any neP = decide (a.map untag ≠ b.map untag) := by
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => simp [zipPad]
    | cons y b => simp [zipPad, neP]
  | cons x a ih =>
    intro b
    cases b with
    | nil => simp [zipPad, neP]
    | cons y b =>
      rw [zipPad, List.any_cons, ih b]
      by_cases h : untag x = untag y <;> simp [neP, h]

theorem zip_any_pf (a : List (Bool ⊕ Bool)) : ∀ b : List (Bool ⊕ Bool),
    (zipPad a b).any pfP = !decide (b.map untag <+: a.map untag) := by
  induction a with
  | nil =>
    intro b
    cases b with
    | nil => simp [zipPad]
    | cons y b => simp [zipPad, pfP]
  | cons x a ih =>
    intro b
    cases b with
    | nil => have := ih []; simp [zipPad, pfP] at this ⊢; exact this
    | cons y b =>
      rw [zipPad, List.any_cons, ih b]
      by_cases h : untag x = untag y <;> simp [pfP, h, List.cons_prefix_cons, eq_comm]

/-! ## The zipping machine -/

/-- The five stacks of the zipping machine. -/
inductive ZpK
  | inp | x | l | r | out
  deriving DecidableEq

instance : Fintype ZpK :=
  ⟨{.inp, .x, .l, .r, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the zipping machine. -/
inductive ZpL
  | rv | sp | zp
  deriving DecidableEq

instance : Fintype ZpL :=
  ⟨{.rv, .sp, .zp}, fun k => by cases k <;> simp⟩

/-- Stack alphabets of the zipping machine. -/
abbrev ZpΓ (G : Type) : ZpK → Type
  | .inp => G
  | .x => G
  | .l => G
  | .r => G
  | .out => Option G × Option G

variable {G : Type}

/-- The program. First the input is reversed onto `x`; then `x` is split:
symbols on which `d` holds go to `l`, the others to `r` (both now in input
order); then `l` and `r` are popped in lockstep and the pairs pushed on `out`. -/
def zpProg (t : G) (d : G → Bool) : ZpL → TM2.Stmt (ZpΓ G) ZpL (Option G × Option G)
  | .rv =>
    .pop .inp (fun s o => (o, s.2))
      (.branch (fun s => s.1.isNone) (.goto fun _ => .sp)
        (.push .x (fun s => s.1.getD t) (.goto fun _ => .rv)))
  | .sp =>
    .pop .x (fun s o => (o, s.2))
      (.branch (fun s => s.1.isNone) (.goto fun _ => .zp)
        (.branch (fun s => d (s.1.getD t))
          (.push .l (fun s => s.1.getD t) (.goto fun _ => .sp))
          (.push .r (fun s => s.1.getD t) (.goto fun _ => .sp))))
  | .zp =>
    .pop .l (fun s o => (o, s.2))
      (.pop .r (fun s o => (s.1, o))
        (.branch (fun s => s.1.isNone && s.2.isNone) (.load (fun _ => (none, none)) .halt)
          (.push .out (fun s => s) (.goto fun _ => .zp))))

/-- The zipping machine. -/
noncomputable def zpMachine [Fintype G] (t : G) (d : G → Bool) : FinTM2 where
  K := ZpK
  k₀ := .inp
  k₁ := .out
  Γ := ZpΓ G
  Λ := ZpL
  main := .rv
  σ := Option G × Option G
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := zpProg t d

/-- The five stacks, given their contents. -/
def zpStk (i x l r : List G) (o : List (Option G × Option G)) : ∀ k, List (ZpΓ G k)
  | .inp => i
  | .x => x
  | .l => l
  | .r => r
  | .out => o

theorem zp_upd_inp (i i' x l r : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .inp i' = zpStk i' x l r o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_x (i x x' l r : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .x x' = zpStk i x' l r o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_l (i x l l' r : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .l l' = zpStk i x l' r o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_r (i x l r r' : List G) (o : List (Option G × Option G)) :
    update (zpStk i x l r o) .r r' = zpStk i x l r' o := by
  funext k; cases k <;> simp [zpStk]

theorem zp_upd_out (i x l r : List G) (o o' : List (Option G × Option G)) :
    update (zpStk i x l r o) .out o' = zpStk i x l r o' := by
  funext k; cases k <;> simp [zpStk]

section ZpSteps

variable (t : G) (d : G → Bool)

theorem zp_step_rv_cons (s : Option G × Option G) (c : G) (i x l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .rv, s, zpStk (c :: i) x l r o⟩ =
      some ⟨some .rv, (some c, s.2), zpStk i (c :: x) l r o⟩ := by
  simp [zpProg, zpStk, zp_upd_inp, zp_upd_x]

theorem zp_step_rv_nil (s : Option G × Option G) (x l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .rv, s, zpStk [] x l r o⟩ =
      some ⟨some .sp, (none, s.2), zpStk [] x l r o⟩ := by
  simp [zpProg, zpStk, zp_upd_inp]

theorem zp_step_sp_l (s : Option G × Option G) (c : G) (i x l r : List G)
    (o : List (Option G × Option G)) (h : d c = true) :
    TM2.step (zpProg t d) ⟨some .sp, s, zpStk i (c :: x) l r o⟩ =
      some ⟨some .sp, (some c, s.2), zpStk i x (c :: l) r o⟩ := by
  simp [zpProg, zpStk, zp_upd_x, zp_upd_l, h]

theorem zp_step_sp_r (s : Option G × Option G) (c : G) (i x l r : List G)
    (o : List (Option G × Option G)) (h : d c = false) :
    TM2.step (zpProg t d) ⟨some .sp, s, zpStk i (c :: x) l r o⟩ =
      some ⟨some .sp, (some c, s.2), zpStk i x l (c :: r) o⟩ := by
  simp [zpProg, zpStk, zp_upd_x, zp_upd_r, h]

theorem zp_step_sp_nil (s : Option G × Option G) (i l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .sp, s, zpStk i [] l r o⟩ =
      some ⟨some .zp, (none, s.2), zpStk i [] l r o⟩ := by
  simp [zpProg, zpStk, zp_upd_x]

theorem zp_step_zp_cc (s : Option G × Option G) (a b : G) (i x l r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x (a :: l) (b :: r) o⟩ =
      some ⟨some .zp, (some a, some b), zpStk i x l r ((some a, some b) :: o)⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r, zp_upd_out]

theorem zp_step_zp_cn (s : Option G × Option G) (a : G) (i x l : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x (a :: l) [] o⟩ =
      some ⟨some .zp, (some a, none), zpStk i x l [] ((some a, none) :: o)⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r, zp_upd_out]

theorem zp_step_zp_nc (s : Option G × Option G) (b : G) (i x r : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x [] (b :: r) o⟩ =
      some ⟨some .zp, (none, some b), zpStk i x [] r ((none, some b) :: o)⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r, zp_upd_out]

theorem zp_step_zp_nn (s : Option G × Option G) (i x : List G)
    (o : List (Option G × Option G)) :
    TM2.step (zpProg t d) ⟨some .zp, s, zpStk i x [] [] o⟩ =
      some ⟨none, (none, none), zpStk i x [] [] o⟩ := by
  simp [zpProg, zpStk, zp_upd_l, zp_upd_r]

theorem zp_rv_loop (l r : List G) (o : List (Option G × Option G)) (y : List G) :
    ∀ (s : Option G × Option G) (x : List G), ∃ s',
      Reach (TM2.step (zpProg t d)) y.length
        ⟨some .rv, s, zpStk y x l r o⟩ ⟨some .rv, s', zpStk [] (y.reverse ++ x) l r o⟩ := by
  induction y with
  | nil => exact fun s x => ⟨s, Reach.refl _ _⟩
  | cons c y ih =>
    intro s x
    obtain ⟨s', h⟩ := ih (some c, s.2) (c :: x)
    refine ⟨s', ?_⟩
    have h' := Reach.head (zp_step_rv_cons t d s c y x l r o) h
    simpa using h'

theorem zp_sp_loop (i : List G) (o : List (Option G × Option G)) (y : List G) :
    ∀ (s : Option G × Option G) (l r : List G), ∃ s',
      Reach (TM2.step (zpProg t d)) y.length
        ⟨some .sp, s, zpStk i y l r o⟩
        ⟨some .sp, s', zpStk i [] ((y.filter d).reverse ++ l)
          ((y.filter (fun g => !d g)).reverse ++ r) o⟩ := by
  induction y with
  | nil => exact fun s l r => ⟨s, Reach.refl _ _⟩
  | cons c y ih =>
    intro s l r
    cases hc : d c with
    | true =>
      obtain ⟨s', h⟩ := ih (some c, s.2) (c :: l) r
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_sp_l t d s c i y l r o hc) h
      simpa [hc] using h'
    | false =>
      obtain ⟨s', h⟩ := ih (some c, s.2) l (c :: r)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_sp_r t d s c i y l r o hc) h
      simpa [hc] using h'

theorem zp_zp_loop (i x : List G) (a : List G) :
    ∀ (b : List G) (s : Option G × Option G) (o : List (Option G × Option G)), ∃ s',
      Reach (TM2.step (zpProg t d)) (zipPad a b).length
        ⟨some .zp, s, zpStk i x a b o⟩
        ⟨some .zp, s', zpStk i x [] [] ((zipPad a b).reverse ++ o)⟩ := by
  induction a with
  | nil =>
    intro b
    induction b with
    | nil =>
      intro s o
      refine ⟨s, ?_⟩
      simpa [zipPad] using Reach.refl (TM2.step (zpProg t d))
        (⟨some .zp, s, zpStk i x [] [] o⟩ : TM2.Cfg _ _ _)
    | cons v b ih =>
      intro s o
      obtain ⟨s', h⟩ := ih (none, some v) ((none, some v) :: o)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_zp_nc t d s v i x b o) h
      simpa [zipPad] using h'
  | cons u a ih =>
    intro b s o
    cases b with
    | nil =>
      obtain ⟨s', h⟩ := ih [] (some u, none) ((some u, none) :: o)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_zp_cn t d s u i x a o) h
      simpa [zipPad] using h'
    | cons v b =>
      obtain ⟨s', h⟩ := ih b (some u, some v) ((some u, some v) :: o)
      refine ⟨s', ?_⟩
      have h' := Reach.head (zp_step_zp_cc t d s u v i x a b o) h
      simpa [zipPad] using h'

/-- The function computed by the zipping machine. -/
def zipFun (d : G → Bool) (y : List G) : List (Option G × Option G) :=
  (zipPad (y.filter d) (y.filter (fun g => !d g))).reverse

theorem zp_initList [Fintype G] (y : List G) :
    initList (zpMachine t d) y = ⟨some ZpL.rv, (none, none), zpStk y [] [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem zp_haltList [Fintype G] (out : List (Option G × Option G)) :
    haltList (zpMachine t d) out = ⟨none, (none, none), zpStk [] [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem zp_run [Fintype G] (y : List G) :
    ∃ m ≤ 4 * y.length + 3,
      (flip bind (zpMachine t d).step)^[m] (some (initList (zpMachine t d) y)) =
        some (haltList (zpMachine t d) (zipFun d y)) := by
  rw [zp_initList]
  obtain ⟨s₁, h₁⟩ := zp_rv_loop t d [] [] [] y (none, none) []
  rw [List.append_nil] at h₁
  have t₁ := zp_step_rv_nil t d s₁ y.reverse [] [] []
  obtain ⟨s₂, h₂⟩ := zp_sp_loop t d [] [] y.reverse (none, s₁.2) [] []
  rw [List.append_nil, List.append_nil, List.filter_reverse, List.filter_reverse,
    List.reverse_reverse, List.reverse_reverse, List.length_reverse] at h₂
  have t₂ := zp_step_sp_nil t d s₂ [] (y.filter d) (y.filter (fun g => !d g)) []
  obtain ⟨s₃, h₃⟩ := zp_zp_loop t d [] [] (y.filter d) (y.filter (fun g => !d g))
    (none, s₂.2) []
  rw [List.append_nil] at h₃
  have t₃ := zp_step_zp_nn t d s₃ [] [] (zipPad (y.filter d) (y.filter (fun g => !d g))).reverse
  have key := ((((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)).trans h₃).trans
    (Reach.single t₃)
  have key' : (flip bind (TM2.step (zpProg t d)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'.trans (congrArg some (zp_haltList t d (zipFun d y)).symm)⟩
  have a₁ := zipPad_length_le (y.filter d) (y.filter (fun g => !d g))
  have a₂ : (y.filter d).length ≤ y.length := List.length_filter_le _ _
  have a₃ : (y.filter (fun g => !d g)).length ≤ y.length := List.length_filter_le _ _
  omega

end ZpSteps

theorem lin_eval (a b N : ℕ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial ℕ).eval N = a * N + b := by
  simp

/-- Zipping the two classes of a list is computable in polynomial time. -/
theorem zipComputable [Fintype G] (t : G) (d : G → Bool) :
    Nonempty (TM2ComputableInPolyTime (id : List G → List G)
      (id : List (Option G × Option G) → List (Option G × Option G)) (zipFun d)) := by
  refine ⟨{
    tm := zpMachine t d
    inputAlphabet := Equiv.refl G
    outputAlphabet := Equiv.refl (Option G × Option G)
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 3
    outputsFun := fun y => ?_ }⟩
  have h : Nonempty (TM2OutputsInTime (zpMachine t d) y (some (zipFun d y))
      (4 * y.length + 3)) := by
    obtain ⟨m, hm, hm'⟩ := zp_run t d y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl (Option G × Option G)).invFun (id (zipFun d y)) =
      zipFun d y := by simp
  rw [lin_eval]
  exact e1.symm ▸ e2.symm ▸ h.some

/-! ## The partition machine -/

/-- The four stacks of the partition machine. -/
inductive PtK
  | inp | l | r | out
  deriving DecidableEq

instance : Fintype PtK :=
  ⟨{.inp, .l, .r, .out}, fun k => by cases k <;> simp⟩

/-- The labels of the partition machine. -/
inductive PtL
  | rd | mr | ml
  deriving DecidableEq

instance : Fintype PtL :=
  ⟨{.rd, .mr, .ml}, fun k => by cases k <;> simp⟩

/-- The program. The input is split: symbols on which `d` holds go to `l`,
the others to `r`; then `r` and after it `l` are moved to `out`. -/
def ptProg (t : G) (d : G → Bool) : PtL → TM2.Stmt (fun _ : PtK => G) PtL (Option G)
  | .rd =>
    .pop .inp (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .mr)
        (.branch (fun s => d (s.getD t))
          (.push .l (fun s => s.getD t) (.goto fun _ => .rd))
          (.push .r (fun s => s.getD t) (.goto fun _ => .rd))))
  | .mr =>
    .pop .r (fun _ o => o)
      (.branch (fun s => s.isNone) (.goto fun _ => .ml)
        (.push .out (fun s => s.getD t) (.goto fun _ => .mr)))
  | .ml =>
    .pop .l (fun _ o => o)
      (.branch (fun s => s.isNone) (.load (fun _ => none) .halt)
        (.push .out (fun s => s.getD t) (.goto fun _ => .ml)))

/-- The partition machine. -/
noncomputable def ptMachine [Fintype G] (t : G) (d : G → Bool) : FinTM2 where
  K := PtK
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => G
  Λ := PtL
  main := .rd
  σ := Option G
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype G)
  m := ptProg t d

/-- The four stacks, given their contents. -/
def ptStk (i l r o : List G) : PtK → List G
  | .inp => i
  | .l => l
  | .r => r
  | .out => o

theorem pt_upd_inp (i i' l r o : List G) :
    update (ptStk i l r o) .inp i' = ptStk i' l r o := by
  funext k; cases k <;> simp [ptStk]

theorem pt_upd_l (i l l' r o : List G) :
    update (ptStk i l r o) .l l' = ptStk i l' r o := by
  funext k; cases k <;> simp [ptStk]

theorem pt_upd_r (i l r r' o : List G) :
    update (ptStk i l r o) .r r' = ptStk i l r' o := by
  funext k; cases k <;> simp [ptStk]

theorem pt_upd_out (i l r o o' : List G) :
    update (ptStk i l r o) .out o' = ptStk i l r o' := by
  funext k; cases k <;> simp [ptStk]

section PtSteps

variable (t : G) (d : G → Bool)

theorem pt_step_rd_l (s : Option G) (c : G) (i l r o : List G) (h : d c = true) :
    TM2.step (ptProg t d) ⟨some .rd, s, ptStk (c :: i) l r o⟩ =
      some ⟨some .rd, some c, ptStk i (c :: l) r o⟩ := by
  simp [ptProg, ptStk, pt_upd_inp, pt_upd_l, h]

theorem pt_step_rd_r (s : Option G) (c : G) (i l r o : List G) (h : d c = false) :
    TM2.step (ptProg t d) ⟨some .rd, s, ptStk (c :: i) l r o⟩ =
      some ⟨some .rd, some c, ptStk i l (c :: r) o⟩ := by
  simp [ptProg, ptStk, pt_upd_inp, pt_upd_r, h]

theorem pt_step_rd_nil (s : Option G) (l r o : List G) :
    TM2.step (ptProg t d) ⟨some .rd, s, ptStk [] l r o⟩ =
      some ⟨some .mr, none, ptStk [] l r o⟩ := by
  simp [ptProg, ptStk, pt_upd_inp]

theorem pt_step_mr_cons (s : Option G) (c : G) (i l r o : List G) :
    TM2.step (ptProg t d) ⟨some .mr, s, ptStk i l (c :: r) o⟩ =
      some ⟨some .mr, some c, ptStk i l r (c :: o)⟩ := by
  simp [ptProg, ptStk, pt_upd_r, pt_upd_out]

theorem pt_step_mr_nil (s : Option G) (i l o : List G) :
    TM2.step (ptProg t d) ⟨some .mr, s, ptStk i l [] o⟩ =
      some ⟨some .ml, none, ptStk i l [] o⟩ := by
  simp [ptProg, ptStk, pt_upd_r]

theorem pt_step_ml_cons (s : Option G) (c : G) (i l r o : List G) :
    TM2.step (ptProg t d) ⟨some .ml, s, ptStk i (c :: l) r o⟩ =
      some ⟨some .ml, some c, ptStk i l r (c :: o)⟩ := by
  simp [ptProg, ptStk, pt_upd_l, pt_upd_out]

theorem pt_step_ml_nil (s : Option G) (i r o : List G) :
    TM2.step (ptProg t d) ⟨some .ml, s, ptStk i [] r o⟩ =
      some ⟨none, none, ptStk i [] r o⟩ := by
  simp [ptProg, ptStk, pt_upd_l]

theorem pt_rd_loop (o : List G) (y : List G) :
    ∀ (s : Option G) (l r : List G), ∃ s',
      Reach (TM2.step (ptProg t d)) y.length
        ⟨some .rd, s, ptStk y l r o⟩
        ⟨some .rd, s', ptStk [] ((y.filter d).reverse ++ l)
          ((y.filter (fun g => !d g)).reverse ++ r) o⟩ := by
  induction y with
  | nil => exact fun s l r => ⟨s, Reach.refl _ _⟩
  | cons c y ih =>
    intro s l r
    cases hc : d c with
    | true =>
      obtain ⟨s', h⟩ := ih (some c) (c :: l) r
      refine ⟨s', ?_⟩
      have h' := Reach.head (pt_step_rd_l t d s c y l r o hc) h
      simpa [hc] using h'
    | false =>
      obtain ⟨s', h⟩ := ih (some c) l (c :: r)
      refine ⟨s', ?_⟩
      have h' := Reach.head (pt_step_rd_r t d s c y l r o hc) h
      simpa [hc] using h'

theorem pt_mr_loop (i l : List G) (r : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (ptProg t d)) r.length
        ⟨some .mr, s, ptStk i l r o⟩ ⟨some .mr, s', ptStk i l [] (r.reverse ++ o)⟩ := by
  induction r with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c r ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pt_step_mr_cons t d s c i l r o) h
    simpa using h'

theorem pt_ml_loop (i r : List G) (l : List G) :
    ∀ (s : Option G) (o : List G), ∃ s',
      Reach (TM2.step (ptProg t d)) l.length
        ⟨some .ml, s, ptStk i l r o⟩ ⟨some .ml, s', ptStk i [] r (l.reverse ++ o)⟩ := by
  induction l with
  | nil => exact fun s o => ⟨s, Reach.refl _ _⟩
  | cons c l ih =>
    intro s o
    obtain ⟨s', h⟩ := ih (some c) (c :: o)
    refine ⟨s', ?_⟩
    have h' := Reach.head (pt_step_ml_cons t d s c i l r o) h
    simpa using h'

/-- The function computed by the partition machine. -/
def partFun (d : G → Bool) (y : List G) : List G :=
  y.filter d ++ y.filter (fun g => !d g)

theorem pt_initList [Fintype G] (y : List G) :
    initList (ptMachine t d) y = ⟨some PtL.rd, none, ptStk y [] [] []⟩ := by
  unfold initList
  congr 1
  funext k
  cases k <;> rfl

theorem pt_haltList [Fintype G] (out : List G) :
    haltList (ptMachine t d) out = ⟨none, none, ptStk [] [] [] out⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

theorem pt_run [Fintype G] (y : List G) :
    ∃ m ≤ 3 * y.length + 3,
      (flip bind (ptMachine t d).step)^[m] (some (initList (ptMachine t d) y)) =
        some (haltList (ptMachine t d) (partFun d y)) := by
  rw [pt_initList]
  obtain ⟨s₁, h₁⟩ := pt_rd_loop t d [] y none [] []
  rw [List.append_nil, List.append_nil] at h₁
  have t₁ := pt_step_rd_nil t d s₁ (y.filter d).reverse (y.filter (fun g => !d g)).reverse []
  obtain ⟨s₂, h₂⟩ := pt_mr_loop t d [] (y.filter d).reverse (y.filter (fun g => !d g)).reverse
    none []
  rw [List.append_nil, List.reverse_reverse, List.length_reverse] at h₂
  have t₂ := pt_step_mr_nil t d s₂ [] (y.filter d).reverse (y.filter (fun g => !d g))
  obtain ⟨s₃, h₃⟩ := pt_ml_loop t d [] [] (y.filter d).reverse none
    (y.filter (fun g => !d g))
  rw [List.reverse_reverse, List.length_reverse] at h₃
  have t₃ := pt_step_ml_nil t d s₃ [] [] (y.filter d ++ y.filter (fun g => !d g))
  have key := ((((h₁.trans (Reach.single t₁)).trans h₂).trans (Reach.single t₂)).trans h₃).trans
    (Reach.single t₃)
  have key' : (flip bind (TM2.step (ptProg t d)))^[_] (some _) = some _ := key
  refine ⟨_, ?_, key'.trans (congrArg some (pt_haltList t d (partFun d y)).symm)⟩
  have a₂ : (y.filter d).length ≤ y.length := List.length_filter_le _ _
  have a₃ : (y.filter (fun g => !d g)).length ≤ y.length := List.length_filter_le _ _
  omega

end PtSteps

/-- Stable partition of a list is computable in polynomial time. -/
theorem partComputable [Fintype G] (t : G) (d : G → Bool) :
    Nonempty (TM2ComputableInPolyTime (id : List G → List G) (id : List G → List G)
      (partFun d)) := by
  refine ⟨{
    tm := ptMachine t d
    inputAlphabet := Equiv.refl G
    outputAlphabet := Equiv.refl G
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun y => ?_ }⟩
  have h : Nonempty (TM2OutputsInTime (ptMachine t d) y (some (partFun d y))
      (3 * y.length + 3)) := by
    obtain ⟨m, hm, hm'⟩ := pt_run t d y
    exact ⟨⟨⟨m, hm'⟩, hm⟩⟩
  have e1 : List.map (Equiv.refl G).invFun (id y) = y := by simp
  have e2 : List.map (Equiv.refl G).invFun (id (partFun d y)) = partFun d y := by simp
  rw [lin_eval]
  exact e1.symm ▸ e2.symm ▸ h.some

/-! ## Combinators at the level of `Nonempty` -/

section Combinators

variable {α β β' γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
  {f : α → β} {g : β → γ}

theorem ptComp (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  obtain ⟨hf⟩ := hf
  obtain ⟨hg⟩ := hg
  exact ⟨compComputableInPolyTime hf hg⟩

/-- The output may be read through another encoding with the same strings. -/
theorem ptReenc {eb' : β' → List βΓ} {f' : α → β'}
    (h : Nonempty (TM2ComputableInPolyTime ea eb f)) (he : ∀ a, eb (f a) = eb' (f' a)) :
    Nonempty (TM2ComputableInPolyTime ea eb' f') := by
  obtain ⟨M⟩ := h
  refine ⟨{ tm := M.tm
            inputAlphabet := M.inputAlphabet
            outputAlphabet := M.outputAlphabet
            time := M.time
            outputsFun := fun a => ?_ }⟩
  rw [← he a]
  exact M.outputsFun a

end Combinators

/-! ## The transducers -/

/-- Phases of a scan of `encodeBitPair (q, false :: encodeBitsWithEnd v ++ p)`:
flag and data positions of the code of `q`, the tag bit, flag and data
positions of the code of `v`, the rest `p`, and a dead phase. -/
inductive Ph
  | q0 | q1 | w | v0 | v1 | p | x
  deriving DecidableEq

instance : Fintype Ph :=
  ⟨{.q0, .q1, .w, .v0, .v1, .p, .x}, fun k => by cases k <;> simp⟩

section Phases

variable {B : Type} (oq ov op : Bool → List B) (mark e : List B)

/-- The scanning transducer: `oq` is written for every bit of the code of
`q`, `ov` for every bit of `v`, `mark` when the code of `v` ends, `op` for
every bit of `p`. -/
def phδ : Ph → Bool → Ph × List B
  | .q0, true => (.q1, oq true)
  | .q0, false => (.w, oq false)
  | .q1, b => (.q0, oq b)
  | .w, true => (.x, [])
  | .w, false => (.v0, [])
  | .v0, true => (.v1, [])
  | .v0, false => (.p, mark)
  | .v1, b => (.v0, ov b)
  | .p, b => (.p, op b)
  | .x, _ => (.x, [])

/-- End-of-input output: `e` if the scan reached `p`. -/
def phFin : Ph → List B
  | .p => e
  | _ => []

theorem ph_p (p : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .p p = p.flatMap op ++ e := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    show op b ++ trRun (phδ oq ov op mark) (phFin e) .p p = _
    rw [ih]
    simp

theorem ph_x (t : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .x t = [] := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    show [] ++ trRun (phδ oq ov op mark) (phFin e) .x t = _
    rw [ih]
    rfl

theorem ph_v (v p : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .v0 (encodeBitsWithEnd v ++ p) =
      v.flatMap ov ++ (mark ++ (p.flatMap op ++ e)) := by
  induction v with
  | nil =>
    show mark ++ trRun (phδ oq ov op mark) (phFin e) .p p = _
    rw [ph_p]
    rfl
  | cons b v ih =>
    show [] ++ (ov b ++ trRun (phδ oq ov op mark) (phFin e) .v0 (encodeBitsWithEnd v ++ p)) = _
    rw [ih]
    simp

theorem ph_q (q rest : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .q0 (encodeBitsWithEnd q ++ rest) =
      (encodeBitsWithEnd q).flatMap oq ++
        trRun (phδ oq ov op mark) (phFin e) .w rest := by
  induction q with
  | nil =>
    show oq false ++ trRun (phδ oq ov op mark) (phFin e) .w rest = _
    simp [encodeBitsWithEnd]
  | cons b q ih =>
    show oq true ++
      (oq b ++ trRun (phδ oq ov op mark) (phFin e) .q0 (encodeBitsWithEnd q ++ rest)) = _
    rw [ih]
    simp [encodeBitsWithEnd]

theorem ph_w_false (t : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .w (false :: t) =
      trRun (phδ oq ov op mark) (phFin e) .v0 t := rfl

theorem ph_w_true (t : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .w (true :: t) = [] := by
  show [] ++ trRun (phδ oq ov op mark) (phFin e) .x t = _
  rw [ph_x]
  rfl

/-- The scan of a well-formed input. -/
theorem ph_good (q v p : List Bool) :
    trRun (phδ oq ov op mark) (phFin e) .q0
        (encodeBitPair (q, false :: (encodeBitsWithEnd v ++ p))) =
      (encodeBitsWithEnd q).flatMap oq ++ (v.flatMap ov ++ (mark ++ (p.flatMap op ++ e))) := by
  show trRun (phδ oq ov op mark) (phFin e) .q0
    (encodeBitsWithEnd q ++ false :: (encodeBitsWithEnd v ++ p)) = _
  rw [ph_q, ph_w_false, ph_v]

end Phases

theorem flatMap_single {A B : Type} (g : A → B) (l : List A) :
    l.flatMap (fun b => [g b]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa using ih

theorem flatMap_none {A B : Type} (l : List A) :
    l.flatMap (fun _ => ([] : List B)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp

/-! ### Well-formedness -/

/-- The well-formedness transducer: writes `true` when the code of `v` ends. -/
def aδ : Ph → Bool → Ph × List Bool := phδ (fun _ => []) (fun _ => []) (fun _ => []) [true]

/-- Well-formedness of the certificate, as computed. -/
def Afun (qw : List Bool × List Bool) : Bool :=
  (trRun aδ (phFin []) .q0 (encodeBitPair qw)).any id

theorem a_v (t : List Bool) :
    (trRun aδ (phFin []) .v0 t).any id = (parse t false).isSome ∧
    (trRun aδ (phFin []) .v1 t).any id = (parse t true).isSome := by
  induction t with
  | nil => exact ⟨rfl, rfl⟩
  | cons b t ih =>
    constructor
    · cases b with
      | true =>
        rw [parse_true_cons]
        exact ih.2
      | false =>
        rw [parse_false_cons]
        rfl
    · rw [parse_cons_true, Option.isSome_map]
      exact ih.1

theorem a_w (w : List Bool) :
    (trRun aδ (phFin []) .w w).any id =
      (decide (w.head? = some false) && (parse w.tail false).isSome) := by
  cases w with
  | nil => rfl
  | cons b t =>
    cases b with
    | true =>
      unfold aδ
      rw [ph_w_true]
      rfl
    | false =>
      rw [show trRun aδ (phFin []) .w (false :: t) = trRun aδ (phFin []) .v0 t from rfl,
        (a_v t).1]
      simp

theorem A_eq (q w : List Bool) :
    Afun (q, w) = (decide (w.head? = some false) && (parse w.tail false).isSome) := by
  rw [← a_w]
  show (trRun aδ (phFin []) .q0 (encodeBitsWithEnd q ++ w)).any id = _
  unfold aδ
  rw [ph_q, flatMap_none]
  rfl

/-! ### Tagging -/

/-- The tagging transducer: the code of `q` and the rest `p` are tagged
right, the decoded bits of `v` are tagged left. -/
def tagδ : Ph → Bool → Ph × List (Bool ⊕ Bool) :=
  phδ (fun b => [Sum.inr b]) (fun b => [Sum.inl b]) (fun b => [Sum.inr b]) []

/-- The tagged list. -/
def tagFun (qw : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  trRun tagδ (phFin []) .q0 (encodeBitPair qw)

/-- The pair read off the tagged list. -/
def splitFun (qw : List Bool × List Bool) : List Bool × List Bool :=
  (lf (tagFun qw), rt (tagFun qw))

theorem split_good (q v p : List Bool) :
    splitFun (q, false :: (encodeBitsWithEnd v ++ p)) = (v, encodeBitsWithEnd q ++ p) := by
  unfold splitFun tagFun tagδ
  rw [ph_good, flatMap_single, flatMap_single, flatMap_single]
  simp [lf_append, rt_append, lf_map_inl, lf_map_inr, rt_map_inl, rt_map_inr]

/-! ### Comparison layout -/

/-- From the tagged pair `(y, encodeBitsWithEnd q ++ p)` to a tagged list
whose left symbols are `encodeBitsWithEnd y ++ p` and whose right symbols are
`q`. -/
def cmpδ : Ph → Bool ⊕ Bool → Ph × List (Bool ⊕ Bool)
  | .w, .inl b => (.w, [Sum.inl true, Sum.inl b])
  | .w, .inr true => (.q1, [Sum.inl false])
  | .w, .inr false => (.p, [Sum.inl false])
  | .q0, .inr true => (.q1, [])
  | .q0, .inr false => (.p, [])
  | .q1, .inr b => (.q0, [Sum.inr b])
  | .p, .inr b => (.p, [Sum.inl b])
  | s, _ => (s, [])

/-- The comparison layout. -/
def cmpFun (yc : List Bool × List Bool) : List (Bool ⊕ Bool) :=
  trRun cmpδ (fun _ => []) .w (encodePair yc)

theorem cmp_p (p : List Bool) :
    lf (trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = p ∧
    rt (trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = [] := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons b p ih =>
    constructor
    · show lf (Sum.inl b :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [lf_inl, ih.1]
    · show rt (Sum.inl b :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [rt_inl, ih.2]

theorem cmp_q (q p : List Bool) :
    lf (trRun cmpδ (fun _ => []) .q0
      ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = p ∧
    rt (trRun cmpδ (fun _ => []) .q0
      ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = q := by
  induction q with
  | nil => exact cmp_p p
  | cons b q ih =>
    constructor
    · show lf (Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [lf_inr, ih.1]
    · show rt (Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [rt_inr, ih.2]

theorem cmp_w (q p : List Bool) :
    lf (trRun cmpδ (fun _ => []) .w
      ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = false :: p ∧
    rt (trRun cmpδ (fun _ => []) .w
      ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = q := by
  cases q with
  | nil =>
    constructor
    · show lf (Sum.inl false :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [lf_inl, (cmp_p p).1]
    · show rt (Sum.inl false :: trRun cmpδ (fun _ => []) .p (p.map Sum.inr)) = _
      rw [rt_inl, (cmp_p p).2]
  | cons b q =>
    constructor
    · show lf (Sum.inl false :: Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [lf_inl, lf_inr, (cmp_q q p).1]
    · show rt (Sum.inl false :: Sum.inr b :: trRun cmpδ (fun _ => []) .q0
        ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr)) = _
      rw [rt_inl, rt_inr, (cmp_q q p).2]

theorem cmp_good (y q p : List Bool) :
    lf (cmpFun (y, encodeBitsWithEnd q ++ p)) = encodeBitsWithEnd y ++ p ∧
    rt (cmpFun (y, encodeBitsWithEnd q ++ p)) = q := by
  have e : encodePair (y, encodeBitsWithEnd q ++ p) =
      y.map Sum.inl ++ ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr) := by
    simp [encodePair]
  unfold cmpFun
  rw [e]
  clear e
  induction y with
  | nil => exact cmp_w q p
  | cons b y ih =>
    constructor
    · show lf (Sum.inl true :: Sum.inl b :: trRun cmpδ (fun _ => []) .w
        (y.map Sum.inl ++ ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr))) = _
      rw [lf_inl, lf_inl, ih.1]
      rfl
    · show rt (Sum.inl true :: Sum.inl b :: trRun cmpδ (fun _ => []) .w
        (y.map Sum.inl ++ ((encodeBitsWithEnd q).map Sum.inr ++ p.map Sum.inr))) = _
      rw [rt_inl, rt_inl, ih.2]

/-- The equality test, as computed: `true` when the strings differ. -/
def Bfun (f : List Bool → List Bool) (qw : List Bool × List Bool) : Bool :=
  (zipFun Sum.isLeft (cmpFun (f (splitFun qw).1, (splitFun qw).2))).any neP

theorem zipFun_any_ne (L : List (Bool ⊕ Bool)) :
    (zipFun Sum.isLeft L).any neP = decide (lf L ≠ rt L) := by
  unfold zipFun
  rw [List.any_reverse, zip_any_ne]
  rfl

theorem zipFun_any_pf (L : List (Bool ⊕ Bool)) :
    (zipFun Sum.isLeft L).any pfP = !decide (rt L <+: lf L) := by
  unfold zipFun
  rw [List.any_reverse, zip_any_pf]
  rfl

theorem B_good (f : List Bool → List Bool) (q v p : List Bool) :
    Bfun f (q, false :: (encodeBitsWithEnd v ++ p)) =
      decide (encodeBitsWithEnd (f v) ++ p ≠ q) := by
  unfold Bfun
  rw [zipFun_any_ne, split_good, (cmp_good (f v) q p).1, (cmp_good (f v) q p).2]

/-! ### The prefix test -/

/-- The transducer for the prefix test: the bits of `v` tagged left, then
the bits of `p` and a final `true` tagged right. -/
def cδ : Ph → Bool → Ph × List (Bool ⊕ Bool) :=
  phδ (fun _ => []) (fun b => [Sum.inl b]) (fun b => [Sum.inr b]) []

/-- The prefix test, as computed: `true` when the test fails. -/
def Cfun (qw : List Bool × List Bool) : Bool :=
  (zipFun Sum.isLeft (trRun cδ (phFin [Sum.inr true]) .q0 (encodeBitPair qw))).any pfP

theorem C_good (q v p : List Bool) :
    Cfun (q, false :: (encodeBitsWithEnd v ++ p)) = !decide ((p ++ [true]) <+: v) := by
  unfold Cfun cδ
  rw [zipFun_any_pf, ph_good, flatMap_none, flatMap_single, flatMap_single]
  simp [lf_append, rt_append, lf_map_inl, lf_map_inr, rt_map_inl, rt_map_inr, lf_nil, rt_nil,
    lf_inr, rt_inr]

/-! ## Assembly -/

theorem A_computable :
    Nonempty (TM2ComputableInPolyTime encodeBitPair encodeBool Afun) :=
  ptComp ⟨transducerComputable encodeBitPair aδ (phFin []) .q0⟩
    ⟨anyComputableInPolyTime (id : List Bool → List Bool) id⟩

theorem C_computable :
    Nonempty (TM2ComputableInPolyTime encodeBitPair encodeBool Cfun) :=
  ptComp (ptComp ⟨transducerComputable encodeBitPair cδ (phFin [Sum.inr true]) .q0⟩
    (zipComputable (Sum.inl false) Sum.isLeft))
    ⟨anyComputableInPolyTime
      (id : List (Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) → _) pfP⟩

theorem split_computable :
    Nonempty (TM2ComputableInPolyTime encodeBitPair encodePair splitFun) := by
  have h := ptComp ⟨transducerComputable encodeBitPair tagδ (phFin []) .q0⟩
    (partComputable (Sum.inl false : Bool ⊕ Bool) Sum.isLeft)
  refine ptReenc h (fun a => ?_)
  show partFun Sum.isLeft (tagFun a) = encodePair (splitFun a)
  unfold partFun
  rw [filter_left, filter_right]
  rfl

theorem B_computable (f : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
    Nonempty (TM2ComputableInPolyTime encodeBitPair encodeBool (Bfun f)) := by
  obtain ⟨hf⟩ := hf
  have hf' : TM2ComputableInPolyTime encodeBits encodeBits f := hf
  exact ptComp (ptComp (ptComp (ptComp split_computable ⟨pairMapComputableInPolyTime hf'⟩)
    ⟨transducerComputable encodePair cmpδ (fun _ => []) .w⟩)
    (zipComputable (Sum.inl false) Sum.isLeft))
    ⟨anyComputableInPolyTime
      (id : List (Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool)) → _) neP⟩

/-- The verifier of the step, written with the three computed tests. -/
theorem verifier_eq (f : List Bool → List Bool) (qw : List Bool × List Bool) :
    (decide (qw.2.head? = some false) &&
      (parse qw.2.tail false).any (fun r =>
        decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) =
      (Afun qw && (!Bfun f qw && !Cfun qw)) := by
  obtain ⟨q, w⟩ := qw
  rw [A_eq]
  cases hp : parse w.tail false with
  | none => simp
  | some r =>
    obtain ⟨v, p⟩ := r
    cases w with
    | nil => rfl
    | cons a t =>
      cases a with
      | true => rfl
      | false =>
        have ht : t = encodeBitsWithEnd v ++ p := (parse_sound t v p).1 hp
        subst ht
        rw [B_good, C_good]
        have hc : (encodeBitsWithEnd (f v) ++ p = q) ↔
            (q = encodeBitsWithEnd (f v) ++ p) := eq_comm
        by_cases h₁ : q = encodeBitsWithEnd (f v) ++ p <;>
          by_cases h₂ : (p ++ [true]) <+: v <;>
          simp [encodeBitPair, hc, h₁, h₂]

theorem main (f : List Bool → List Bool)
    (hf : Nonempty (TM2ComputableInPolyTime id id f)) :
    IsPolyTimeVerifier (fun qw =>
      decide (qw.2.head? = some false) &&
      (parse qw.2.tail false).any (fun r =>
        decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) := by
  obtain ⟨hA⟩ := A_computable
  obtain ⟨hB⟩ := B_computable f hf
  obtain ⟨hC⟩ := C_computable
  have h := bothComputableInPolyTime (fun a b => a && b) hA
    (bothComputableInPolyTime (fun a b => !a && !b) hB hC)
  have e : (fun qw : List Bool × List Bool =>
      decide (qw.2.head? = some false) &&
      (parse qw.2.tail false).any (fun r =>
        decide (qw.1 = encodeBitPair (f r.1, r.2) ∧ (r.2 ++ [true]) <+: r.1))) =
      fun qw => Afun qw && (!Bfun f qw && !Cfun qw) := funext (verifier_eq f)
  rw [e]
  exact ⟨h⟩

end

end

end R1H2

theorem OMA.solution : OMA.R_opg_p_vs_np_R1_H2_R1.H2 :=
  fun f hf => R1H2.main f hf
